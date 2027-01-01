/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawClosure

/-! Tests for raw polynomial-time tails and left folds of lists. -/

open Cslib.Complexity.PolynomialEncoding

-- Each element of a list with the element after it.
example : PolyRaw fun l : List ℕ => l.zip l.tail :=
  (PolyRaw.id.pair (.tailList .id)).comp .zip

-- A fold with a shared context: the last element below a bound, or `0` if there is none.
example : PolyRaw fun p : ℕ × List ℕ => p.2.foldl (fun c n => if n < p.1 then n else c) 0 := by
  refine PolyRaw.foldlLinear (f := fun p c n => if n < p.1 then n else c) .snd (.const 0)
    ((((PolyRaw.snd.pair ((PolyRaw.fst.comp .fst).comp .fst)).comp .natLt).ite .snd
      (PolyRaw.fst.comp .snd)).congr fun p => by simp) 0 fun p c n => ?_
  split <;> omega
