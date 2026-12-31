/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.IntegerProgrammingDefs
import CSLibExt.Complexity.NPComplete.IntegerProgrammingHardness
import CSLibExt.Complexity.NPComplete.IntegerProgrammingIntegerProgrammingMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# INTEGER PROGRAMMING is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.IntegerProgramming

/-- **INTEGER PROGRAMMING is NP-complete.** The decision problem INTEGER PROGRAMMING belongs to NP,
and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

An instance gives finitely many pairs `(x, b)` of an integer `m`-tuple `x` and an integer `b`, an
integer `m`-tuple `c` and an integer `B`. The question is whether some integer `m`-tuple `y`
satisfies `x · y ≤ b` for every pair `(x, b)` and `c · y ≥ B`. Numbers are written in binary, and
bit strings that decode to no well-formed instance are no-instances.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), problem [MP1] INTEGER
PROGRAMMING; R. M. Karp, "Reducibility among combinatorial problems" (1972); I. Borosh and
L. B. Treybig (1976), doi:10.1090/S0002-9939-1976-0396605-3; C. H. Papadimitriou (1981),
doi:10.1145/322276.322287 (not read; unverified). -/
public theorem integerProgramming_npComplete :
    Cslib.Complexity.NPComplete integerProgrammingDec :=
  Cslib.Complexity.NPComplete.mk integerProgramming_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_integerProgramming)

end MetaMathlibExt.Complexity.NPComplete.IntegerProgramming
