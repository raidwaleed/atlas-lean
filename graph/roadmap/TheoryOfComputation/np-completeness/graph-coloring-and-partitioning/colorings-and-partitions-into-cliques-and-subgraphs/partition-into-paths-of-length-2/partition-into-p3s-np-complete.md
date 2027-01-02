# PARTITION INTO PATHS OF LENGTH 2 is NP-complete

The decision problem PARTITION INTO PATHS
OF LENGTH 2 belongs to NP, and every decision problem in NP has a polynomial-time many-one
reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PARTITION INTO PATHS OF LENGTH 2 belongs to NP](partition-into-p3s-mem-np.md), and [SAT reduces to PARTITION INTO PATHS OF LENGTH 2](sat-dec-poly-many-one-red-partition-into.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- Michael R. Garey and David S. Johnson, *Computers and Intractability* (1979), PARTITION INTO PATHS; Martin E. Dyer and Alan M. Frieze, "On the complexity of partitioning graphs into connected subgraphs", Discrete Applied Mathematics 10 (1985), 139-153.
