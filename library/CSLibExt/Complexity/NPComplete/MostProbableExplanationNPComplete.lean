/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MostProbableExplanationDefs
import CSLibExt.Complexity.NPComplete.MostProbableExplanationMemNP
import CSLibExt.Complexity.NPComplete.MostProbableExplanationSatDecPolyManyOneRedMostProbableExplanation
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# MOST PROBABLE EXPLANATION in Bayesian networks is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.MostProbableExplanation

/-- **MOST PROBABLE EXPLANATION in Bayesian networks is NP-complete:** the decision problem on
bitstrings belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction
to it.

Instance: an integer $d \ge 1$; a Bayesian network on variables $X_0, \dots, X_{n-1}$ ($n \ge 0$)
with values in $\{0, \dots, d-1\}$, the parents of $X_k$ being distinct variables $X_j$ with $j <
k$, with, for each value combination $u$ of the parents, rationals $\theta_{x|u} \in [0, 1]$
summing to 1 over $x$; evidence $e$ fixing values of distinct variables; and a rational $p$ of any
sign, numbers in binary. Question: is there an assignment $x$ of all variables agreeing with $e$
with $\prod_k \theta_{x_k | x_{\mathrm{pa}(k)}} > p$?

Source: S. E. Shimony, "Finding MAPs for belief networks is NP-hard", Artificial Intelligence 68
(1994), 399-410, doi:10.1016/0004-3702(94)90072-8 (not read; unverified).

Source: J. D. Park and A. Darwiche, "Complexity results and approximation strategies for MAP
explanations", Journal of Artificial Intelligence Research 21 (2004), 101-133,
doi:10.1613/jair.1236 (not read; unverified). Preprint: arXiv:1107.0024 (not read; unverified). -/
public theorem mostProbableExplanation_npComplete :
    Cslib.Complexity.NPComplete mostProbableExplanationDec :=
  Cslib.Complexity.NPComplete.mk mostProbableExplanation_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_mostProbableExplanation)

end MetaMathlibExt.Complexity.NPComplete.MostProbableExplanation
