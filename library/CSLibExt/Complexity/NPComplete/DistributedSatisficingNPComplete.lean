/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DistributedSatisficingDefs
import CSLibExt.Complexity.NPComplete.DistributedSatisficingHardness
import CSLibExt.Complexity.NPComplete.DistributedSatisficingMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# DISTRIBUTED SATISFICING is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.DistributedSatisficing

/-- **DISTRIBUTED SATISFICING is NP-complete:** the decision problem on bitstrings belongs to NP,
and every decision problem in NP has a polynomial-time many-one reduction to it.

Instance: finite sets $Y_I = \{0, \dots, a-1\}$, $Y_{II} = \{0, \dots, b-1\}$ of observations and
$U_I = \{0, \dots, c-1\}$, $U_{II} = \{0, \dots, d-1\}$ of decisions ($a, b, c, d \ge 0$, any may
be empty), and a finite list of allowed quadruples $(y_I, y_{II}, u_I, u_{II})$ in $Y_I \times
Y_{II} \times U_I \times U_{II}$. Question: are there maps $\gamma_I : Y_I \to U_I$ and
$\gamma_{II} : Y_{II} \to U_{II}$ such that $(y_I, y_{II}, \gamma_I(y_I), \gamma_{II}(y_{II}))$ is
allowed for all $y_I \in Y_I$ and $y_{II} \in Y_{II}$?

Source: C. H. Papadimitriou and J. Tsitsiklis, "On the complexity of designing distributed
protocols", Information and Control 53 (1982), 211-218, doi:10.1016/S0019-9958(82)91034-8, Section
2 (DISTRIBUTED SATISFICING) and Theorem 1 (not read; unverified). -/
public theorem distributedSatisficing_npComplete :
    Cslib.Complexity.NPComplete distributedSatisficingDec :=
  Cslib.Complexity.NPComplete.mk distributedSatisficing_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_distributedSatisficing)

end MetaMathlibExt.Complexity.NPComplete.DistributedSatisficing
