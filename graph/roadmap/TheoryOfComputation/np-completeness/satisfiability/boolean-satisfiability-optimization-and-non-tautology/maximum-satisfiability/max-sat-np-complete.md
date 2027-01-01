# MAXIMUM SATISFIABILITY is NP-complete

The decision problem [MAXIMUM SATISFIABILITY](max-sat-dec.md) over
bitstrings lies in NP, and every decision problem in NP has a polynomial-time many-one
reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

## Proof sketch

(derived here from the prerequisites; not the source's proof)

The proof has two independent parts: [MAXIMUM SATISFIABILITY belongs to NP](max-sat-mem-np.md), and [SAT reduces to MAXIMUM SATISFIABILITY](sat-dec-poly-many-one-red-max-sat.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- Michael R. Garey and David S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness* (1979), MAXIMUM SATISFIABILITY.
