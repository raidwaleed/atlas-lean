# TETRAVEX is NP-complete

The TETRAVEX decision problem lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Instance: a side length `n` and `n²` unit square tiles, each edge of which is labelled with a number. Question: can each tile be placed within an `n × n` square, every tile used exactly once and none rotated, such that all neighbouring edges are labelled with an identical number?

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TETRAVEX belongs to NP](tetravex-mem-np.md), and [SAT reduces to TETRAVEX](sat-dec-poly-many-one-red-tetravex.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- Y. Takenaga and T. Walsh, "Tetravex is NP-complete", Information Processing Letters 99 (2006), 171-174, doi:10.1016/j.ipl.2006.04.010 (arXiv:0903.1147).
