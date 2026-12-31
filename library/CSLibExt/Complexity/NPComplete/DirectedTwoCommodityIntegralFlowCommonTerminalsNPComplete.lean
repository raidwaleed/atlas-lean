/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlowCommonTerminalsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlowCommonTerminalsHardness
import CSLibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlowCommonTerminalsMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# DIRECTED TWO-COMMODITY INTEGRAL FLOW with common terminals and restricted arcs is NP-complete

The variant of DIRECTED TWO-COMMODITY INTEGRAL FLOW with `s₁ = s₂`, `t₁ = t₂` and
commodity-restricted arcs belongs to NP (`directedTwoCommodityIntegralFlowCommonTerminals_mem_NP`),
and SAT, which is NP-complete, reduces to it
(`satDec_polyManyOneRed_directedTwoCommodityIntegralFlowCommonTerminals`).

## References

* M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*, W. H. Freeman (1979), problem [ND38] DIRECTED TWO-COMMODITY INTEGRAL FLOW,
  p. 216, comment (not read; unverified).
* S. Even, A. Itai, and A. Shamir, "On the complexity of timetable and multicommodity flow
  problems", SIAM Journal on Computing 5 (1976), 691-703, doi:10.1137/0205048 (not read;
  unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlowCommonTerminals

/-- **DIRECTED TWO-COMMODITY INTEGRAL FLOW with `s₁ = s₂`, `t₁ = t₂` and commodity-restricted arcs
is NP-complete.** The decision problem belongs to NP, and every decision problem in NP has a
polynomial-time many-one reduction to it.

Sources: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [ND38] DIRECTED TWO-COMMODITY INTEGRAL FLOW, p. 216,
comment (not read; unverified); S. Even, A. Itai, and A. Shamir, "On the complexity of timetable and
multicommodity flow problems", SIAM Journal on Computing 5 (1976), 691-703, doi:10.1137/0205048 (not
read; unverified). -/
public theorem directedTwoCommodityIntegralFlowCommonTerminals_npComplete :
    Cslib.Complexity.NPComplete directedTwoCommodityIntegralFlowCommonTerminalsDec :=
  .mk directedTwoCommodityIntegralFlowCommonTerminals_mem_NP
    (.of_polyManyOneRed Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_directedTwoCommodityIntegralFlowCommonTerminals)

end MetaMathlibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlowCommonTerminals
