/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.BetweennessDefs
import CSLibExt.Complexity.NPComplete.BetweennessMemNP
import CSLibExt.Complexity.NPComplete.BetweennessSatDecPolyManyOneRedBetweenness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# BETWEENNESS is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.Betweenness

/-- **BETWEENNESS is NP-complete:** the decision problem on bitstrings belongs to NP, and every
decision problem in NP has a polynomial-time many-one reduction to it.

Instance: a natural number $n$ and a finite list $T$ (possibly empty) of triples $(a, b, c)$ of
pairwise distinct elements of $\{0, \dots, n-1\}$. Question: is there a linear ordering of $\{0,
\dots, n-1\}$ in which, for every triple $(a, b, c)$ in $T$, $b$ lies strictly between $a$ and $c$
(either $a < b < c$ or $c < b < a$ in the ordering)?

Source: Michael R. Garey and David S. Johnson, *Computers and Intractability* (1979), BETWEENNESS
(not read; unverified); Jaroslav Opatrný, "Total ordering problem", SIAM Journal on Computing 8
(1979), 111-114 (not read; unverified). -/
public theorem betweenness_npComplete :
    Cslib.Complexity.NPComplete betweennessDec :=
  Cslib.Complexity.NPComplete.mk betweenness_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_betweenness)

end MetaMathlibExt.Complexity.NPComplete.Betweenness
