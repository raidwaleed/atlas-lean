# QUADRATIC EQUATIONS OVER GF[2] is NP-complete

The decision problem QUADRATIC EQUATIONS OVER GF[2] belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [ALGEBRAIC EQUATIONS OVER GF(2) with at most two variables per term belongs to NP](quadratic-equations-over-gf2-mem-np.md), and [SAT reduces to ALGEBRAIC EQUATIONS OVER GF(2) with at most two variables per term](sat-dec-poly-many-one-red-quadratic-equa.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [AN9] ALGEBRAIC EQUATIONS OVER GF[2], p. 251, comment: "Remains NP-complete even if none of the polynomials has a term involving more than two variables", credited there to L. G. Valiant (1977, private communication; not available).
