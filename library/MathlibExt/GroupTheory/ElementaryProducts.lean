/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.PGroup

/-! # Elementary groups in Brauer induction -/

@[expose] public section

namespace ElementaryProducts

universe u

/-- A group `E` is `p`-elementary if `p` is prime and `E` is isomorphic to a direct
product of a finite `p`-group and a finite cyclic group whose order is not divisible by `p`.
Either factor may be trivial. For finite `P`, `IsPGroup.iff_card` expresses the first
factor's order as `p ^ a` for some `a : ℕ`, including `a = 0`.

Source: [The Mathlib Community, *Mathlib* (IsPGroup.iff_card)][mathlib-v4-36-0].

Source: [K. Česnavičius, *Local factors valued in normal domains* (author's version of
15 October 2014, §5.2, terminology only)][cesnavicius2014local] (not read; unverified). -/
def atPrime (p : ℕ) (E : Type u) [Group E] : Prop :=
  p.Prime ∧ ∃ (P C : Type u) (_ : Group P) (_ : Group C),
    Finite P ∧ Finite C ∧ IsPGroup p P ∧ IsCyclic C ∧ ¬ p ∣ Nat.card C ∧ Nonempty (E ≃* P × C)

/-- A group is elementary if it is `p`-elementary for some prime `p`. For a subgroup
`H : Subgroup E`, `elementary H` applies this definition to `H` with its inherited group
structure. Finiteness follows from the two finite factors in `atPrime`. -/
def elementary (E : Type u) [Group E] : Prop :=
  ∃ p : ℕ, atPrime p E

end ElementaryProducts
