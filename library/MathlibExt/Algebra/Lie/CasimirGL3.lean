/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Theorems/Thm_LanglandsTunnell_CubicInduction_WhittakerBlock_casimir_archDeriv_and_comm.lean`
and
`P2M/Sol/S_LanglandsTunnell_CubicInduction_WhittakerBlock_casimir_archDeriv_and_comm.lean`
(https://github.com/anthropics/fermats-last-theorem):
Compared with the source files at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`.
Copyright 2026 Anthropic, PBC
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The upstream NOTICE also credits:
Mathlib — https://github.com/leanprover-community/mathlib4
Copyright (c) the respective Mathlib authors, as recorded in the headers of the
Mathlib source files.
Released under the Apache License, Version 2.0.
The source is machine-generated proof code built around a proof-extraction
framework; the statements and proofs are reused here with that machinery
removed and the names restated in Mathlib style.
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Fin

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

namespace CasimirGL3

variable {A : Type*} [NonUnitalRing A]

/-- The three Casimir elements attached to a family `E i j` in a ring `A`,
which need not have a unit:
the trace, the quadratic contraction, and the cubic contraction. In the
 motivating example `E i j` are the archimedean derivative operators of
`GL₃`, acting on smooth vectors. -/
public def casimir1 (E : Fin 3 → Fin 3 → A) : A :=
  ∑ i : Fin 3, E i i

/-- See `casimir1`. -/
public def casimir2 (E : Fin 3 → Fin 3 → A) : A :=
  ∑ i : Fin 3, ∑ j : Fin 3, E i j * E j i

/-- See `casimir1`. -/
public def casimir3 (E : Fin 3 → Fin 3 → A) : A :=
  ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, E i j * (E j k * E k i)

theorem casimir1_eq_sum (E : Fin 3 → Fin 3 → A) :
    casimir1 E = ∑ i : Fin 3, E i i :=
  rfl

theorem casimir2_eq_sum (E : Fin 3 → Fin 3 → A) :
    casimir2 E = ∑ i : Fin 3, ∑ j : Fin 3, E i j * E j i :=
  rfl

theorem casimir3_eq_sum (E : Fin 3 → Fin 3 → A) :
    casimir3 E = ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      E i j * (E j k * E k i) :=
  rfl

/-- The `𝔤𝔩₃` bracket relations for a family `E i j`: the commutator of
`E a b` with `E c d` is `δ b c • E a d - δ d a • E c b`. This is the only
input from the archimedean derivative operators used in the proof. -/
public def IsBracketFamily (E : Fin 3 → Fin 3 → A) : Prop :=
  ∀ a b c d : Fin 3, E a b * E c d - E c d * E a b =
    (if b = c then E a d else 0) - (if d = a then E c b else 0)

variable {E : Fin 3 → Fin 3 → A}

/-- The condition on two `3 × 3` families in a possibly nonunital ring that the commutator
of `E a b` with `F i j` is `δ b i • F a j - δ j a • F i b` for all four indices.
Taking `F = E` gives the bracket family condition. -/
private def BracketAction (E F : Fin 3 → Fin 3 → A) : Prop :=
  ∀ a b i j : Fin 3, E a b * F i j - F i j * E a b =
    (if b = i then F a j else 0) - (if j = a then F i b else 0)

variable {F G : Fin 3 → Fin 3 → A}

/-- In a possibly nonunital ring, if the `3 × 3` family `E` acts by the bracket rule
on both `F` and `G`, it acts by the same rule on their matrix product. -/
private theorem BracketAction.mul (hF : BracketAction E F) (hG : BracketAction E G) :
    BracketAction E (fun i j => ∑ k, F i k * G k j) := by
  intro a b i j
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  have step (k : Fin 3) : E a b * (F i k * G k j) - F i k * G k j * E a b =
      (E a b * F i k - F i k * E a b) * G k j + F i k * (E a b * G k j - G k j * E a b) := by
    simp only [sub_mul, mul_sub, mul_assoc, sub_add_sub_cancel]
  -- The two deltas on the contracted index give opposite copies of the same term.
  simp only [step, hF a b, hG a b, sub_mul, mul_sub, ite_zero_mul, mul_ite_zero,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, ← Finset.ite_sum_zero, sub_add_sub_cancel]

/-- In a possibly nonunital ring, if the `3 × 3` family `E` acts by the bracket rule
on `F`, the trace of `F` commutes with each entry of `E`. -/
private theorem BracketAction.trace (hF : BracketAction E F) (a b : Fin 3) :
    Commute (∑ i, F i i) (E a b) := by
  apply Commute.symm
  apply sub_eq_zero.mp
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  simp only [hF a b, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, sub_self]

/-- The first Casimir commutes with every generator of a bracket family. -/
public theorem casimir1_commute_generator (hE : IsBracketFamily E) (i j : Fin 3) :
    Commute (casimir1 E) (E i j) :=
  BracketAction.trace hE i j

/-- The second Casimir commutes with every generator of a bracket family. -/
public theorem casimir2_commute_generator (hE : IsBracketFamily E) (i j : Fin 3) :
    Commute (casimir2 E) (E i j) :=
  (BracketAction.mul hE hE).trace i j

/-- The third Casimir commutes with every generator of a bracket family. -/
public theorem casimir3_commute_generator (hE : IsBracketFamily E) (i j : Fin 3) :
    Commute (casimir3 E) (E i j) := by
  simpa only [casimir3, Finset.mul_sum] using
    (BracketAction.mul hE (BracketAction.mul hE hE)).trace i j

/-- The first and second Casimirs of a bracket family commute. -/
public theorem commute_casimir1_casimir2 (hE : IsBracketFamily E) :
    Commute (casimir1 E) (casimir2 E) :=
  Commute.sum_left _ _ _ fun i _ => (casimir2_commute_generator hE i i).symm

/-- The first and third Casimirs of a bracket family commute. -/
public theorem commute_casimir1_casimir3 (hE : IsBracketFamily E) :
    Commute (casimir1 E) (casimir3 E) :=
  Commute.sum_left _ _ _ fun i _ => (casimir3_commute_generator hE i i).symm

/-- The second and third Casimirs of a bracket family commute. -/
public theorem commute_casimir2_casimir3 (hE : IsBracketFamily E) :
    Commute (casimir2 E) (casimir3 E) :=
  Commute.sum_left _ _ _ fun i _ => Commute.sum_left _ _ _ fun j _ =>
    (casimir3_commute_generator hE i j).symm.mul_left (casimir3_commute_generator hE j i).symm

/-- The Casimir elements of a `𝔤𝔩₃` bracket family commute with every
generator of the family, and they commute with each other. In the motivating
example the generators are the archimedean derivative operators on smooth
vectors for `GL₃`, and the Casimirs are the operators `casimir1`,
`casimir2`, and `casimir3` built from them. -/
public theorem casimir_comm_and_generator_comm (hE : IsBracketFamily E) :
    (∀ i j : Fin 3,
      casimir1 E * E i j = E i j * casimir1 E ∧
        casimir2 E * E i j = E i j * casimir2 E ∧
          casimir3 E * E i j = E i j * casimir3 E) ∧
      casimir1 E * casimir2 E = casimir2 E * casimir1 E ∧
        casimir1 E * casimir3 E = casimir3 E * casimir1 E ∧
          casimir2 E * casimir3 E = casimir3 E * casimir2 E :=
  ⟨fun i j => ⟨(casimir1_commute_generator hE i j).eq,
      (casimir2_commute_generator hE i j).eq,
      (casimir3_commute_generator hE i j).eq⟩,
    (commute_casimir1_casimir2 hE).eq, (commute_casimir1_casimir3 hE).eq,
    (commute_casimir2_casimir3 hE).eq⟩

end CasimirGL3
