# Equal weights and invariance of the complete packet measure

Let $n = d + 1 \ge 2$, let $K$ be a totally real number field of degree $n$ with an ordered enumeration $\sigma$ of its real embeddings, and let $M \subset K$ be a full lattice. The *packet* $\mathcal P_\sigma(M)$ and its measure $\mu_{M, \sigma}$ are those of [the complete volume-weighted torus packet measure](complete-packet-measure.md): $\mathcal P_\sigma(M)$ is the set of the orbits

$$
\{L_\sigma(M')\, \varepsilon\, a(u) : u \in \mathbb R^d\} \subset X_n,
$$

where $M'$ runs over the full lattices locally homothetic to $M$ and $\varepsilon$ over the diagonal matrices with entries $\pm 1$ and determinant $1$, and $\mu_{M, \sigma}$ is the mean of the probability measures $\mu_O$ of the orbits $O \in \mathcal P_\sigma(M)$, weighted by their volumes. As on [the page on the period group](period-group-and-volume-of-a-diagonal-orbit.md), the points of $X_n$ are the lattices of covolume $1$ in $\mathbb R^n$ and $L_\sigma(M')$ is the unimodular lattice of $M'$.

1. The packet is finite, and all its orbits have the same volume. Hence $\mu_{M, \sigma}$ is the average of the measures $\mu_O$, $O \in \mathcal P_\sigma(M)$, all with weight $1 / \#\mathcal P_\sigma(M)$.
2. $\mu_{M, \sigma}$ is invariant under right translation by every positive diagonal matrix of determinant $1$, and under the map $L \mapsto L \varepsilon$ for every diagonal matrix $\varepsilon$ with entries $\pm 1$, of either determinant.
3. If $M'$ is locally homothetic to $M$, then $\mathcal P_\sigma(M') = \mathcal P_\sigma(M)$ and $\mu_{M', \sigma} = \mu_{M, \sigma}$. In particular $\mu_{\alpha M, \sigma} = \mu_{M, \sigma}$ for $\alpha \in K^\times$.

## Depends on

- [The complete volume-weighted torus packet measure](complete-packet-measure.md)
- [Period group and volume of the diagonal orbit of a lattice in a totally real field](period-group-and-volume-of-a-diagonal-orbit.md), for $X_n$ as a set of lattices.

## Proof depends on

- [Lattices with a given multiplier ring fall into finitely many classes](lattices-with-a-given-multiplier-ring.md)
- [Period group and volume of the diagonal orbit of a lattice in a totally real field](period-group-and-volume-of-a-diagonal-orbit.md)
- [Weak approximation with a finite target and prescribed signs](../../adeles-class-field-theory/ray-class-groups/exists-ne-zero-with-target-and-sign.md), only for an element of $K^\times$ with prescribed signs at the real embeddings.

## Expansion

A good expansion first shows that multiplying $M'$ by $\alpha \in K^\times$ changes its orbit by the signs of $\alpha$; the finiteness of the packet and its invariance under all sign matrices both follow from this.

## Sources

- ATLAS, [The complete volume-weighted torus packet measure](complete-packet-measure.md), for the definitions only. The main results are derived here.
- M. Einsiedler, E. Lindenstrauss, P. Michel and A. Venkatesh, *Distribution of periodic torus orbits and Duke's theorem for cubic fields*, Ann. of Math. (2) 173 (2011), 815–885 (not read; unverified), for packets of periodic torus orbits.
