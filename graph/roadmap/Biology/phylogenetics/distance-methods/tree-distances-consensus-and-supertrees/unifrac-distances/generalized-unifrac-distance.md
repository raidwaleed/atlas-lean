# Generalized UniFrac distance

**Setting.** Let $T$ be any finite directed graph, and give each arc $b$ a real length $l_b$; the arcs are called branches. In the phylogenetic setting $T$ is a rooted phylogeny with its branches directed away from the root. The leaves of $T$ are the vertices without an outgoing arc. A community (sample) $i$ has an abundance in $[0, \infty)$ at each leaf. For a branch $b = (u, v)$ let $p_{ib}$ be the proportion of the individuals in sample $i$ that descend from $b$: the total abundance of $i$ at the leaves that can be reached from $v$ along arcs ($v$ included), divided by the total abundance of $i$ at all leaves. If the total abundance of $i$ is $0$, put $p_{ib} = 0$.

**Definition.** Let $\alpha$ be a real number. The *generalized UniFrac* distance of two samples $i, j$ with the parameter $\alpha$ is

$$d_g(i,j,\alpha) = \frac{\sum_b l_b\,(p_{ib} + p_{jb})^\alpha \left|\dfrac{p_{ib} - p_{jb}}{p_{ib} + p_{jb}}\right|}{\sum_b l_b\,(p_{ib} + p_{jb})^\alpha},$$

where both sums run over the branches $b$ of $T$ with $p_{ib} + p_{jb} \neq 0$; the other branches are omitted. If the denominator is $0$, put $d_g(i,j,\alpha) = 0$.

## Remarks

See [Unweighted UniFrac distance](unifrac-distances-as-branch-sums.md) and [Raw weighted UniFrac distance](raw-weighted-unifrac-distance.md).

In the source $T$ is a rooted phylogeny on the taxa, with branches $b = 1, \dots, B$ of lengths $l_b > 0$, and $\alpha \in [0,1]$. The definition itself does not need this.

The source's claims beyond the statement above. For $\alpha = 1$ the distance $d_g(i,j,1)$ is the [normalized weighted UniFrac distance](normalized-weighted-unifrac-distance.md) $d_{wn}(i,j)$.

## Sources

- J. Fukuyama, "Emphasis on the deep or shallow parts of the tree provides a new characterization of phylogenetic distances", *Genome Biology* (2019), Background, Eqs. (1)–(4). <https://doi.org/10.1186/s13059-019-1735-y> (PMC6599322)
