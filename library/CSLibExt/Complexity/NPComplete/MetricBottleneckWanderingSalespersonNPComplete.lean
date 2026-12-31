/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MetricBottleneckWanderingSalespersonDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.MetricBottleneckWanderingSalespersonHardness
import CSLibExt.Complexity.NPComplete.MetricBottleneckWanderingSalespersonMemNP

/-!
# METRIC BOTTLENECK WANDERING SALESPERSON is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.MetricBottleneckWanderingSalesperson

/-- **METRIC BOTTLENECK WANDERING SALESPERSON is NP-complete.** The decision problem
`metricBottleneckWanderingSalespersonDec` belongs to NP, and every decision problem in NP reduces to
it by a polynomial-time many-one reduction.

Sources: P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems* (web edition,
2000), entry MINIMUM METRIC BOTTLENECK WANDERING SALESPERSON PROBLEM; D. S. Hochbaum and D. B.
Shmoys, "A unified approach to approximation algorithms for bottleneck problems", Journal of the ACM
33 (1986), 533-550, doi:10.1145/5925.5933; M. R. Garey and D. S. Johnson, *Computers and
Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT39]
HAMILTONIAN PATH BETWEEN TWO POINTS (none of them read; unverified). -/
public theorem metricBottleneckWanderingSalesperson_npComplete :
    Cslib.Complexity.NPComplete metricBottleneckWanderingSalespersonDec :=
  Cslib.Complexity.NPComplete.mk metricBottleneckWanderingSalesperson_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_metricBottleneckWanderingSalesperson)

end MetaMathlibExt.Complexity.NPComplete.MetricBottleneckWanderingSalesperson
