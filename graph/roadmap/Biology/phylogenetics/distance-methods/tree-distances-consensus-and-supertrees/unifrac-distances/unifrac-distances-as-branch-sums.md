# Unweighted UniFrac distance

**Setting.** Let $T$ be any finite directed graph, and give each arc $b$ a real length $l_b$; the arcs are called branches. In the phylogenetic setting $T$ is a rooted phylogeny with its branches directed away from the root. The leaves of $T$ are the vertices without an outgoing arc. A community (sample) $i$ has an abundance in $[0, \infty)$ at each leaf. For a branch $b = (u, v)$ let $p_{ib}$ be the proportion of the individuals in sample $i$ that descend from $b$: the total abundance of $i$ at the leaves that can be reached from $v$ along arcs ($v$ included), divided by the total abundance of $i$ at all leaves. If the total abundance of $i$ is $0$, put $p_{ib} = 0$.

**Definition.** The *unweighted UniFrac* distance of two samples $i, j$ is the total length of the branches that are unique to one of the two communities, divided by the total length of all branches:

$$d_u(i,j) = \frac{\sum_b l_b \,\bigl|\mathbf 1(p_{ib} > 0) - \mathbf 1(p_{jb} > 0)\bigr|}{\sum_b l_b},$$

where both sums run over all branches of $T$, and $\mathbf 1(\cdot)$ is $1$ if the condition holds and $0$ otherwise. If $\sum_b l_b = 0$, put $d_u(i,j) = 0$.

## Remarks

See [Raw weighted UniFrac distance](raw-weighted-unifrac-distance.md), [Normalized weighted UniFrac distance](normalized-weighted-unifrac-distance.md) and [Generalized UniFrac distance](generalized-unifrac-distance.md).

In the source $T$ is a rooted phylogeny on the taxa, with branches $b = 1, \dots, B$ of lengths $l_b > 0$. The definition itself does not need this.

The source's claims beyond the statement above, for a rooted phylogeny with positive branch lengths.

- The proportions can be computed recursively: a leaf branch carries its leaf's abundance and an internal branch the sum over its child branches, normalized by the sample total.
- Unweighted UniFrac depends only on presence and absence.
- **Branch contributions.** Since each UniFrac distance is built from sums over the branches, one can ask for the share of a branch. The share of $b$ in $d_u$ is $l_b\,|\mathbf 1(p_{ib} > 0) - \mathbf 1(p_{jb} > 0)| \big/ \bigl(d_u(i,j)\sum_{b'} l_{b'}\bigr)$, if $d_u(i,j) > 0$. A branch contributes to $d_u$ only if exactly one sample has descendants below it. In the raw weighted distance $d_w$ the contribution of $b$ is $l_b\,|p_{ib} - p_{jb}|$, its length times the difference in descendant proportion.
- In real microbiome data, deep branches (many descendants) are shared by almost all samples and contribute little to $d_u$ but much to $d_w$. So on such data unweighted UniFrac emphasizes shallow parts of the phylogeny and weighted UniFrac deep parts, with generalized UniFrac in between as its parameter $\alpha$ varies. In the source's antibiotic time course, branches with at most 9 descendants carry about 90% of unweighted but only about 25% of weighted UniFrac.

## Sources

- J. Fukuyama, "Emphasis on the deep or shallow parts of the tree provides a new characterization of phylogenetic distances", *Genome Biology* (2019), Background, Eqs. (1)–(4), Results ("Branch contributions", Fig. 1) and Appendix Eqs. (16)–(17). <https://doi.org/10.1186/s13059-019-1735-y> (PMC6599322)
