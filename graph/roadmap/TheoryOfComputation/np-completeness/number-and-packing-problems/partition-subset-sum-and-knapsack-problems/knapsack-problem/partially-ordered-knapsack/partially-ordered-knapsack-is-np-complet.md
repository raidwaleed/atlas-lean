# PARTIALLY ORDERED KNAPSACK is NP-complete

The decision problem [PARTIALLY ORDERED KNAPSACK](partially-ordered-knapsack-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Instance: a finite list of elements $u_0, \dots, u_{n-1}$ ($n \ge 0$), each with a positive integer size $s(u)$ and a positive integer value $v(u)$; a strict partial order $<$ on them (irreflexive and transitive), given as the list of its pairs; and positive integers $B$ and $K$, numbers in binary. Question: is there a subset $U'$ such that $u \in U'$ and $u' < u$ imply $u' \in U'$, with $\sum_{u \in U'} s(u) \le B$ and $\sum_{u \in U'} v(u) \ge K$?

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

## Proof sketch

(derived here from the prerequisites; not the source's proof)

The proof has two independent parts: [PARTIALLY ORDERED KNAPSACK belongs to NP](partially-ordered-knapsack-mem-np.md), and [SAT reduces to PARTIALLY ORDERED KNAPSACK](sat-dec-poly-many-one-red-partially-orde.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [MP12] PARTIALLY ORDERED KNAPSACK.
- D. S. Johnson and K. A. Niemi, "On knapsacks, partitions, and a new dynamic programming technique for trees", Mathematics of Operations Research 8 (1983), 1-14, doi:10.1287/moor.8.1.1.
