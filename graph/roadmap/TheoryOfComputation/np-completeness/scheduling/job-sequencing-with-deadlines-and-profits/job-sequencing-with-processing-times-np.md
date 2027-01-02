# JOB SEQUENCING WITH DEADLINES, PROCESSING TIMES, AND PROFITS is NP-complete

The decision
problem of job sequencing with deadlines, processing times and profits on bitstrings is
NP-complete: it belongs to NP, and every decision problem in NP has a polynomial-time many-one
reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [JOB SEQUENCING WITH DEADLINES, PROCESSING TIMES, AND PROFITS belongs to NP](job-sequencing-with-processing-times-mem.md), and [SAT reduces to JOB SEQUENCING WITH DEADLINES, PROCESSING TIMES, AND PROFITS](sat-dec-poly-many-one-red-job-sequencing.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- Michael R. Garey and David S. Johnson, *Computers and Intractability* (1979), SEQUENCING WITH DEADLINES AND PROFITS (arbitrary processing times); Richard M. Karp, "Reducibility among combinatorial problems" (1972).
