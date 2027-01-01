# Adams consensus is not non-contradictory in general

There is a profile $(T_1,T_2)$ of rooted phylogenetic trees on six taxa whose [Adams consensus](adams-consensus.md) tree has a cluster that is compatible neither with $T_1$ nor with $T_2$: for $i=1,2$ there is a cluster of $T_i$ from which it is not disjoint and with which it is not nested.

## Remarks

One example on the taxa $1,\ldots,6$, listing the clusters other than the set of all taxa and the single taxa: $T_1$ has $\{1,2\}$, $\{1,2,3\}$, $\{5,6\}$, $\{4,5,6\}$, and $T_2$ has $\{1,5\}$, $\{1,4,5\}$, $\{2,6\}$, $\{2,3,6\}$. The consensus tree has the cluster $\{2,3\}$, which overlaps $\{1,2\}$ and $\{2,6\}$. This is not part of the formal statement.

See also [Monotonic and non-contradictory consensus methods](monotonic-and-non-contradictory-consensus-methods.md) for the definition of a non-contradictory method.

## Sources

- Mareike Fischer, Michael Hendriksen, "A survey of the monotonicity and non-contradiction of consensus methods and supertree methods", arXiv:2102.04502 (2021), Proposition 3.4, <https://doi.org/10.48550/arXiv.2102.04502> (not read; unverified).
