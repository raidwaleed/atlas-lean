# COMPARATIVE CONTAINMENT is NP-complete

The [COMPARATIVE CONTAINMENT](comparative-containment-dec.md) decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here [NP-complete](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md) means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

## Proof sketch

The proof has two independent parts: [COMPARATIVE CONTAINMENT belongs to NP](comparative-containment-mem-np.md), and [SAT reduces to COMPARATIVE CONTAINMENT](sat-dec-poly-many-one-red-comparative-co.md), by a polynomial-time many-one reduction from SAT to this problem. Since SAT is [NP-complete](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md) and NP-hardness [transfers along polynomial-time many-one reductions](../../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md), this polynomial-time many-one reduction gives NP-hardness.

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SP10] COMPARATIVE CONTAINMENT, p. 223 ("Reference: [Plaisted, 1976]. Transformation from VERTEX COVER.") (not read; unverified).
- D. A. Plaisted, "Some polynomial and integer divisibility problems are NP-hard", Proc. 17th Annual Symposium on Foundations of Computer Science (FOCS 1976), 264-267, doi:10.1109/SFCS.1976.29 (not read; unverified).
