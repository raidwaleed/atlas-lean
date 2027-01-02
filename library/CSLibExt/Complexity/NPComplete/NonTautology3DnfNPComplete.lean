/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.NonTautology3DnfDefs
import CSLibExt.Complexity.NPComplete.NonTautology3DnfMemNP
import CSLibExt.Complexity.NPComplete.NonTautology3DnfSatDecPolyManyOneRedNonTautology3Dnf
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# NON-TAUTOLOGY OF 3DNF is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.NonTautology3Dnf

/-- **NON-TAUTOLOGY OF 3DNF is NP-complete:** the decision problem on bitstrings belongs to NP, and
every decision problem in NP has a polynomial-time many-one reduction to it.

Instance: a number $n$ and a Boolean expression $E$ in disjunctive normal form over $u_0, \dots,
u_{n-1}$ with at least one disjunct, each disjunct a conjunction of exactly three literals (a
literal may repeat, and complementary literals may occur together). Question: is there a truth
assignment to $u_0, \dots, u_{n-1}$ that makes $E$ false, that is, under which every disjunct has a
false literal?

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [LO8] NON-TAUTOLOGY, comment: remains NP-complete
for E in disjunctive normal form with three literals per disjunct (not read; unverified). S. A.
Cook, "The complexity of theorem-proving procedures", Proceedings of the 3rd Annual ACM Symposium
on Theory of Computing (1971), 151-158, doi:10.1145/800157.805047 (not read; unverified). -/
public theorem nonTautology3Dnf_npComplete :
    Cslib.Complexity.NPComplete nonTautology3DnfDec :=
  Cslib.Complexity.NPComplete.mk nonTautology3Dnf_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_nonTautology3Dnf)

end MetaMathlibExt.Complexity.NPComplete.NonTautology3Dnf
