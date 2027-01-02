# PARALLEL PROCESSOR TOTAL FLOW TIME is NP-complete

The decision problem [PARALLEL PROCESSOR TOTAL FLOW TIME](parallel-processor-total-flow-time-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

In other words, it is [NP-complete](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md): it is in NP and it is NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

## Proof sketch

The proof has two independent parts: [PARALLEL PROCESSOR TOTAL FLOW TIME belongs to NP](parallel-processor-total-flow-time-mem-n.md), and [SAT reduces to PARALLEL PROCESSOR TOTAL FLOW TIME](sat-dec-poly-many-one-red-parallel-proce.md) by a polynomial-time many-one reduction. Since SAT is NP-complete by the [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md) and [NP-hardness transfers along polynomial-time many-one reductions](../../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md), the reduction gives NP-hardness.

## Remarks

For one processor and a schedule that respects the release times, the total flow time is the total completion time minus the sum $R$ of the release times. Take the one-machine completion-time decision problem with at least one task, positive integer lengths, nonnegative integer release times and a positive integer bound $B$. If $B>R$, use one processor, add $1$ to every release time and set the flow-time bound to $B-R$. Shifting the start times by $1$ preserves the answer. If $B\le R$, the completion-time instance is a no-instance.

## Sources

- P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems* (web edition, 2000), problem MINIMUM PARALLEL PROCESSOR TOTAL FLOW TIME (decision version) (not read; unverified).
- J. K. Lenstra, A. H. G. Rinnooy Kan and P. Brucker, "Complexity of machine scheduling problems", Annals of Discrete Mathematics 1 (1977), 343-362, doi:10.1016/S0167-5060(08)70743-X (the problem `1|rⱼ|∑ Cⱼ`, total completion time on one machine with release dates, is strongly NP-hard) (not read; unverified).
