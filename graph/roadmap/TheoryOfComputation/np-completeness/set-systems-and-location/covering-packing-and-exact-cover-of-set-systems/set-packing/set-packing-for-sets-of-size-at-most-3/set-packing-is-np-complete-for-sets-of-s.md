# SET PACKING is NP-complete for sets of size at most 3

The decision problem [SET PACKING](set-packing-set-size-at-most-three-dec.md), restricted to collections whose sets all have at most 3 elements, belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here [NP-complete](../../../../../complexity-classes/mahaney-s-theorem/npcomplete.md) means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

## Proof sketch

The proof has two independent parts: [SET PACKING belongs to NP for sets of size at most 3](set-packing-set-size-at-most-three-mem-n.md), and [SAT reduces to SET PACKING for sets of size at most 3](sat-dec-poly-many-one-red-set-packing-se.md), a reduction in the direction from SAT to this problem. Since SAT is [NP-complete](../../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md) and NP-hardness [transfers along polynomial-time many-one reductions](../../../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md), the reduction gives NP-hardness.

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), p. 221, problem [SP3] SET PACKING (comment: remains NP-complete even if all `c ∈ C` have `|c| ≤ 3`).
- R. M. Karp, "Reducibility among combinatorial problems", in *Complexity of Computer Computations*, Plenum Press (1972), 85-103, doi:10.1007/978-1-4684-2001-2_9.
