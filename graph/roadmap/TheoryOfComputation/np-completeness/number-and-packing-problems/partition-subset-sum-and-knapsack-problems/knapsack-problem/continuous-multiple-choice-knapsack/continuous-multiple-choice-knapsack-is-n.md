# CONTINUOUS MULTIPLE CHOICE KNAPSACK is NP-complete

The decision problem [CONTINUOUS MULTIPLE CHOICE KNAPSACK](continuous-multiple-choice-knapsack-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Instance: $m \ge 0$ blocks $U_1, \dots, U_m$, each a nonempty finite list of elements $u$, each with a positive integer size $s(u)$ and a positive integer value $v(u)$, and positive integers $B$ and $K$, numbers in binary. Question: can one choose one element $u_i$ in each block $U_i$ and rational numbers $0 \le r_i \le 1$ such that $\sum_i r_i s(u_i) \le B$ and $\sum_i r_i v(u_i) \ge K$?

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

## Proof sketch

(derived here from the prerequisites; not the source's proof)

The proof has two independent parts: [CONTINUOUS MULTIPLE CHOICE KNAPSACK belongs to NP](continuous-multiple-choice-knapsack-mem.md), and [SAT reduces to CONTINUOUS MULTIPLE CHOICE KNAPSACK](sat-dec-poly-many-one-red-continuous-mul-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [MP11] CONTINUOUS MULTIPLE CHOICE KNAPSACK.
- T. Ibaraki, "Approximate algorithms for the multiple-choice continuous knapsack problems", Journal of the Operations Research Society of Japan 23 (1980), 28-63, doi:10.15807/jorsj.23.28.
