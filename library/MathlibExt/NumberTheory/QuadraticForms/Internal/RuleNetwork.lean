/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.NeighbourDiagram
import Mathlib.Data.Nat.Prime.Basic

/-!
# Selecting the slots of a neighbour diagram

The same prime block may occur in many different tests. Verify the block once and restrict
its move labels to precisely the signed primes in each test.
-/

open Matrix

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Neighbour.Diagram

/- A default outside the range of the table; an actual slot must pass `supported`. -/
def zeroBlock : Block := ⟨0, ⟨0,0,0⟩,0⟩

/- Block selected by the absolute value of the signed prime. -/
def atPrime (D : Diagram) (i p : ℕ) : Block :=
  ((D.row i).find? fun b => b.p == p).getD zeroBlock

/- Check the availability of every requested prime at every non-target vertex. -/
def supported (D : Diagram) (r : List ℤ) : Bool :=
  r.all fun q =>
    let p := q.natAbs
    decide (p.Prime ∧ p ≠ 2 ∧ ¬ (p : ℤ) ∣ Receiver.det D.entry.stage.T) &&
      (List.range D.entry.others.length).all fun i => (D.atPrime i p).p == p

end NumberTheory.QuadraticForms.Internal.Neighbour.Diagram
