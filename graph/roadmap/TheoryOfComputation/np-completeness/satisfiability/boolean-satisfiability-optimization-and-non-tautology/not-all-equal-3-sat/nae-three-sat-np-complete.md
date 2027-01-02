# NOT-ALL-EQUAL 3-SAT is NP-complete

The decision problem [NOT-ALL-EQUAL 3-SAT](nae-three-sat-dec.md) over
bitstrings belongs to NP, and every decision problem in NP has a polynomial-time many-one
reduction to it.

Instance: a number $n$ and a finite list (possibly empty) of clauses over the variables $u_0, \dots, u_{n-1}$, each clause a list of exactly three literals (a literal may repeat). Question: is there a truth assignment to $u_0, \dots, u_{n-1}$ under which every clause contains at least one true literal and at least one false literal?

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

## Proof sketch

(derived here from the prerequisites; not the source's proof)

The proof has two independent parts: [NOT-ALL-EQUAL 3-SAT belongs to NP](nae-three-sat-mem-np.md), and [SAT reduces to NOT-ALL-EQUAL 3-SAT](sat-dec-poly-many-one-red-nae-three-sat.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- Michael R. Garey and David S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness* (1979), NOT-ALL-EQUAL 3-SAT; Thomas J. Schaefer, "The complexity of satisfiability problems" (1978).
