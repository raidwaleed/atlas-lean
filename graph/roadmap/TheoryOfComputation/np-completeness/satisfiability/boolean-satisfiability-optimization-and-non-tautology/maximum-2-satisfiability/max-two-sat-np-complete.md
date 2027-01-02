# MAXIMUM 2-SATISFIABILITY is NP-complete

The decision problem [MAXIMUM 2-SATISFIABILITY](max-two-sat-dec.md)
over bitstrings lies in NP, and every decision problem in NP has a polynomial-time many-one
reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

## Proof sketch

(derived here from the prerequisites; not the source's proof)

The proof has two independent parts: [MAXIMUM 2-SATISFIABILITY belongs to NP](max-two-sat-mem-np.md), and [SAT reduces to MAXIMUM 2-SATISFIABILITY](sat-dec-poly-many-one-red-max-two-sat.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- Michael R. Garey and David S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness* (1979), MAXIMUM 2-SATISFIABILITY.
