# MINIMUM LENGTH GENERATOR SEQUENCE is NP-complete

The decision problem MINIMUM LENGTH GENERATOR SEQUENCE belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MINIMUM LENGTH GENERATOR SEQUENCE belongs to NP](minimum-length-generator-sequence-mem-np.md), and [SAT reduces to MINIMUM LENGTH GENERATOR SEQUENCE](sat-dec-poly-many-one-red-minimum-length.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- D. S. Johnson, "The NP-completeness column: an ongoing guide", J. Algorithms 3 (1982), 288-300, doi:10.1016/0196-6774(82)90026-8, problem [5] MINIMUM LENGTH GENERATOR SEQUENCE.
- S. Even and O. Goldreich, "The minimum-length generator sequence problem is NP-hard", J. Algorithms 2 (1981), 311-313, doi:10.1016/0196-6774(81)90029-8.
