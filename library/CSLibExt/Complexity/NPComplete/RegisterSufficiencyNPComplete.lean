/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.RegisterSufficiencyDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.RegisterSufficiencySatDecPolyManyOneRedRegisterSufficiency
import CSLibExt.Complexity.NPComplete.RegisterSufficiencyMemNP

/-! # NP-completeness of REGISTER SUFFICIENCY -/

namespace MetaMathlibExt.Complexity.NPComplete.RegisterSufficiency

/-- **REGISTER SUFFICIENCY is NP-complete.**
For a directed acyclic graph and a positive bound, the question is whether an ordering and
register sets satisfying the computation rules fit within that bound.
The decision problem belongs to NP and every decision problem in NP reduces to it by a
polynomial-time many-one reduction. Undecodable strings and malformed instances are rejected.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [PO1] (not read; unverified); R. Sethi,
*Complete register allocation problems*, SIAM Journal on Computing 4 (1975), 226–248
(not read; unverified). -/
public theorem registerSufficiency_npComplete :
    Cslib.Complexity.NPComplete registerSufficiencyDec :=
  Cslib.Complexity.NPComplete.mk registerSufficiency_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_registerSufficiency)

end MetaMathlibExt.Complexity.NPComplete.RegisterSufficiency
