# ARRAY PARTITION is NP-complete

The decision problem [ARRAY PARTITION](array-partition-dec.md) belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Instance: an $n \times n$ array $A$ of non-negative integers ($n \ge 0$), a positive integer $p$ and a non-negative integer $K$, numbers in binary. Question: are there integers $0 = h_0 < h_1 < \dots < h_p = n$ and $0 = v_0 < v_1 < \dots < v_p = n$ such that for all $0 \le i, j < p$ the sum of the entries $A[r, c]$ ($0 \le r, c < n$) with $h_i \le r < h_{i+1}$ and $v_j \le c < v_{j+1}$ is at most $K$?

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

## Proof sketch

(derived here from the prerequisites; not the source's proof)

The proof has two independent parts: [ARRAY PARTITION belongs to NP](array-partition-mem-np.md), and [SAT reduces to ARRAY PARTITION](sat-dec-poly-many-one-red-array-partitio.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- M. Grigni and F. Manne, "On the complexity of the generalized block distribution", in *Parallel Algorithms for Irregularly Structured Problems (IRREGULAR '96)*, Lecture Notes in Computer Science 1117, Springer (1996), 319-326, doi:10.1007/BFb0030123, Theorem 2 ("GBD is NP-Complete"; the reduction from BALANCED COMPLETE BIPARTITE SUBGRAPH builds a square zero-one array with `p = q` and `K = 1`, and the conclusion notes that GBD "remains NP-complete for any derived cost function such as the sum of the elements in a block").
- P. Crescenzi and V. Kann, *A compendium of NP optimization problems* (2000), problem MINIMUM ARRAY PARTITION.
