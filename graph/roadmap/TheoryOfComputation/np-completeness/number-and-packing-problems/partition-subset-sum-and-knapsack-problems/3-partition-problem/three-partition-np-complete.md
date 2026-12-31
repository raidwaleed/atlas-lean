# 3-PARTITION is NP-complete

The decision problem 3-PARTITION on bitstrings is in NP, and
every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [3-PARTITION belongs to NP](three-partition-mem-np.md), and [SAT reduces to 3-PARTITION](sat-dec-poly-many-one-red-three-partitio.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- Michael R. Garey and David S. Johnson, *Computers and Intractability* (1979), 3-PARTITION (strongly NP-complete).
