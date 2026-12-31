/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaxCutCographsWeightsOneTwoDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MaxCutCographsWeightsOneTwoHardness
import CSLibExt.Complexity.NPComplete.MaxCutCographsWeightsOneTwoMaxCutCographsWeightsOneTwoMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# WEIGHTED MAXIMUM CUT ON COGRAPHS WITH WEIGHTS 1 AND 2 is NP-complete

This module proves `maxCutCographsWeightsOneTwo_npComplete` from the membership in NP and the
reduction from SAT.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaxCutCographsWeightsOneTwo

/-- **WEIGHTED MAXIMUM CUT ON COGRAPHS WITH WEIGHTS 1 AND 2 is NP-complete.** The decision problem
WEIGHTED MAXIMUM CUT ON COGRAPHS WITH WEIGHTS 1 AND 2 belongs to NP, and every decision problem in
NP has a polynomial-time many-one reduction to it.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [ND16] MAX CUT, p. 210 (the problem);
D. S. Johnson, "The NP-completeness column: an ongoing guide", J. Algorithms 8 (1987), 438-448,
doi:10.1016/0196-6774(87)90021-6, recording a result of H. L. Bodlaender (both not read;
unverified). -/
public theorem maxCutCographsWeightsOneTwo_npComplete :
    Cslib.Complexity.NPComplete maxCutCographsWeightsOneTwoDec :=
  Cslib.Complexity.NPComplete.mk maxCutCographsWeightsOneTwo_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_maxCutCographsWeightsOneTwo)

end MetaMathlibExt.Complexity.NPComplete.MaxCutCographsWeightsOneTwo
