# Raw weighted UniFrac distance

**Setting.** Let $T$ be any finite directed graph, and give each arc $b$ a real length $l_b$; the arcs are called branches. In the phylogenetic setting $T$ is a rooted phylogeny with its branches directed away from the root. The leaves of $T$ are the vertices without an outgoing arc. A community (sample) $i$ has an abundance in $[0, \infty)$ at each leaf. For a branch $b = (u, v)$ let $p_{ib}$ be the proportion of the individuals in sample $i$ that descend from $b$: the total abundance of $i$ at the leaves that can be reached from $v$ along arcs ($v$ included), divided by the total abundance of $i$ at all leaves. If the total abundance of $i$ is $0$, put $p_{ib} = 0$.

**Definition.** The *raw weighted UniFrac* distance of two samples $i, j$ is

$$d_w(i,j) = \sum_b l_b\, |p_{ib} - p_{jb}|,$$

where the sum runs over all branches of $T$.

## Remarks

See [Raw weighted UniFrac and the earth mover's distance](raw-weighted-unifrac-and-the-earth-movers-distance.md), [Normalized weighted UniFrac distance](normalized-weighted-unifrac-distance.md) and [Unweighted UniFrac distance](unifrac-distances-as-branch-sums.md).

In the source $T$ is a rooted phylogeny on the taxa, with branches $b = 1, \dots, B$ of lengths $l_b > 0$. The definition itself does not need this.

## Sources

- J. Fukuyama, "Emphasis on the deep or shallow parts of the tree provides a new characterization of phylogenetic distances", *Genome Biology* (2019), Background, Eqs. (1)–(4). <https://doi.org/10.1186/s13059-019-1735-y> (PMC6599322)
