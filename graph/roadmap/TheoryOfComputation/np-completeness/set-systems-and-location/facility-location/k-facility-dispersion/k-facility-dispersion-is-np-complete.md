# K-FACILITY DISPERSION is NP-complete

The decision problem [K-FACILITY DISPERSION](k-facility-dispersion-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here [NP-complete](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md) means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

## Proof sketch

The proof has two independent parts: [K-FACILITY DISPERSION belongs to NP](k-facility-dispersion-mem-np.md), and [SAT reduces to K-FACILITY DISPERSION](sat-dec-poly-many-one-red-k-facility-dis.md), by a polynomial-time many-one reduction from SAT to this problem. Since SAT is [NP-complete](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md) and NP-hardness [transfers along polynomial-time many-one reductions](../../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md), this many-one reduction gives NP-hardness.

## Sources

- P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems* (web edition, 2000), problem MAXIMUM K-FACILITY DISPERSION (not read; unverified).
- S. S. Ravi, D. J. Rosenkrantz, and G. K. Tayi, "Heuristic and special case algorithms for dispersion problems", Operations Research 42 (1994), 299-310, doi:10.1287/opre.42.2.299 (not read; unverified).
