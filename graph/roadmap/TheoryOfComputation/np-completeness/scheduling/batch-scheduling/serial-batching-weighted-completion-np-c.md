# SERIAL BATCHING, WEIGHTED COMPLETION TIME is NP-complete

The decision problem SERIAL BATCHING, WEIGHTED COMPLETION TIME belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SERIAL-BATCHING TOTAL WEIGHTED COMPLETION TIME belongs to NP](serial-batching-weighted-completion-mem.md), and [SAT reduces to SERIAL-BATCHING TOTAL WEIGHTED COMPLETION TIME](sat-dec-poly-many-one-red-serial-batchin-3.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- S. Albers and P. Brucker, "The complexity of one-machine batching problems", Discrete Applied Mathematics 47(2) (1993), 87-107, doi:10.1016/0166-218X(93)90085-3 (unary NP-hardness; text not available to the author); P. Baptiste and A. Jouglet, "On minimizing total tardiness in a serial batching problem", RAIRO Operations Research 35(1) (2001), 107-115, doi:10.1051/ro:2001105 (the model, and Table 1: "1|s-batch|Σw_iC_i, unary NP-Hard", citing Albers and Brucker).
