/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.QuadraticProgrammingDefs
import CSLibExt.Complexity.NPComplete.QuadraticProgrammingHardness
import CSLibExt.Complexity.NPComplete.QuadraticProgrammingQuadraticProgrammingMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# QUADRATIC PROGRAMMING is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.QuadraticProgramming

/-- **QUADRATIC PROGRAMMING is NP-complete.** The decision problem QUADRATIC PROGRAMMING belongs to
NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

An instance gives finitely many pairs `(x, b)` of a rational `m`-tuple `x` and a rational number
`b`, two rational `m`-tuples `c` and `d` and a rational number `B`. The question is whether some
rational `m`-tuple `y` satisfies `x · y ≤ b` for every pair `(x, b)` and `∑ᵢ (cᵢ yᵢ² + dᵢ yᵢ) ≥ B`.
Numerators and denominators are written in binary, and bit strings that decode to no well-formed
instance are no-instances.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), problem [MP2]
QUADRATIC PROGRAMMING; S. Sahni, "Computationally related problems" (1974), doi:10.1137/0203021;
S. A. Vavasis, "Quadratic programming is in NP" (1990), doi:10.1016/0020-0190(90)90100-C
(not read; unverified). -/
public theorem quadraticProgramming_npComplete :
    Cslib.Complexity.NPComplete quadraticProgrammingDec :=
  Cslib.Complexity.NPComplete.mk quadraticProgramming_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_quadraticProgramming)

end MetaMathlibExt.Complexity.NPComplete.QuadraticProgramming
