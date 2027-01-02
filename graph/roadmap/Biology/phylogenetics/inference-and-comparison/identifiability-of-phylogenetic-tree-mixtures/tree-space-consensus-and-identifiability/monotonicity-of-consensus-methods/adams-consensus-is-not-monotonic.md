# Adams consensus is not monotonic in general

There are profiles $(T_1,T_2)$ and $(T_1',T_2')$ of rooted phylogenetic trees on five taxa such that $T_i'$ refines $T_i$ for $i=1,2$ (every cluster of $T_i$ is a cluster of $T_i'$), but the [Adams consensus](adams-consensus.md) tree of $(T_1',T_2')$ does not refine that of $(T_1,T_2)$.

## Remarks

One example on the taxa $1,2,3,4,5$, listing the clusters other than the set of all taxa and the single taxa: $T_1=T_1'$ has $\{1,2,3\}$ and $\{1,2,3,4\}$, $T_2$ has $\{1,2\}$ and $\{3,4\}$, and $T_2'$ has $\{1,2\}$, $\{3,4\}$ and $\{1,2,3,4\}$. Then $\{3,4\}$ is a cluster of the first consensus tree and not of the second. This is not part of the formal statement.

See also [Monotonic and non-contradictory consensus methods](monotonic-and-non-contradictory-consensus-methods.md) for the definition of a monotonic method.

## Sources

- Mareike Fischer, Michael Hendriksen, "A survey of the monotonicity and non-contradiction of consensus methods and supertree methods", arXiv:2102.04502 (2021), Proposition 3.2, <https://doi.org/10.48550/arXiv.2102.04502> (not read; unverified).
