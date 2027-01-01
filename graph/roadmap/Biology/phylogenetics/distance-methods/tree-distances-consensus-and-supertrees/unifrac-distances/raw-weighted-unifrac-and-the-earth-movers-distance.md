# Raw weighted UniFrac and the earth mover's distance

Let $T$ be a finite rooted phylogeny: a finite directed graph without directed cycles, with a root that no arc enters, such that exactly one arc enters each other vertex and every vertex can be reached from the root. The arcs are the branches. Give each branch $b$ a length $l_b \ge 0$.

Let $i$ and $j$ be two samples with abundances in $[0, \infty)$ at the leaves, the vertices without an outgoing arc, and with positive total abundances. Let $\mu_i$ be the probability measure on the vertex set $V$ of $T$ that gives each leaf its share of the total abundance of $i$ and gives every other vertex the mass $0$, and define $\mu_j$ in the same way. For vertices $x, y$ let $d_T(x, y)$ be the total length of the branches $(u, v)$ such that exactly one of $x$ and $y$ can be reached from $v$ along arcs ($v$ included).

**Theorem.** Among the transport costs $\int d_T \, d\pi$ of the [couplings](../../../../../MeasureTheory/optimal-transport/kantorovich-duality/is-coupling.md) $\pi$ of $\mu_i$ and $\mu_j$ there is a least one, and it is the [raw weighted UniFrac distance](raw-weighted-unifrac-distance.md)

$$d_w(i,j) = \sum_b l_b\, |p_{ib} - p_{jb}|,$$

where $p_{ib}$ is the share of the total abundance of $i$ at the leaves that can be reached from $v$, for $b = (u, v)$.

In other words, raw weighted UniFrac equals the earth mover's distance between the two abundance distributions on the tree, with branch lengths as transport costs.

## Proof sketch

For a branch $b = (u, v)$ let $V_b$ be the set of the vertices that can be reached from $v$. Then $\mu_i(V_b) = p_{ib}$ and $\mu_j(V_b) = p_{jb}$. By the definition of $d_T$,

$$\int d_T \, d\pi = \sum_b l_b\, \pi\bigl\{(x, y) : \text{exactly one of } x, y \text{ lies in } V_b\bigr\}.$$

*Lower bound.* The mass in the sum is at least $|\mu_i(V_b) - \mu_j(V_b)|$ for each coupling $\pi$, since $\mu_i$ and $\mu_j$ are its marginals. As $l_b \ge 0$, each cost is at least $d_w(i,j)$.

*A coupling that attains it.* Go through the vertices from the leaves to the root, and at each vertex match as much of the mass of $\mu_i$ that is still unmatched below it as possible with such mass of $\mu_j$. Then below $v$ the mass $\min(\mu_i(V_b), \mu_j(V_b))$ is matched inside $V_b$, and the rest, of size $|\mu_i(V_b) - \mu_j(V_b)|$, belongs to one of the two samples and is matched outside $V_b$ later. At the root all mass is matched, since both totals are $1$. So for this coupling the mass in the sum is equal to $|p_{ib} - p_{jb}|$ for every branch $b$.

## Sources

- J. Fukuyama, "Emphasis on the deep or shallow parts of the tree provides a new characterization of phylogenetic distances", *Genome Biology* (2019), Background, Eqs. (1)–(4). <https://doi.org/10.1186/s13059-019-1735-y> (PMC6599322) The proof is derived here.
