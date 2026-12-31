# Splits of a binary tree from approximate path products

Let $T$ be a [binary tree](../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/unrooted-binary-tree.md) with $n\ge4$ labelled leaves, let $0<y<1$, and let each edge $e$ have a number $\theta(e)$ with $0<\theta(e)\le y$. For different leaves $i,j$ let $\theta_{ij}$ be the product of the $\theta(e)$ over the edges $e$ on the path from $i$ to $j$.

Let $\hat\theta_{ij}=\hat\theta_{ji}$ be real numbers, for all pairs of different leaves, and let $\delta\ge0$ and $t>0$ be such that

$$
|\hat\theta_{ij}-\theta_{ij}|\le\delta\quad\text{for all }i\ne j,\qquad \delta\,(1+y)<t\,(1-y).
$$

Let $Q_t$ be the set of the splits $ij|kl$ of four different leaves such that all six numbers $\hat\theta$ between these leaves are at least $t$ and

$$
\hat\theta_{ij}\hat\theta_{kl}>\max(\hat\theta_{ik}\hat\theta_{jl},\ \hat\theta_{il}\hat\theta_{jk}).
$$

Then $Q_t$ consists of exactly those splits of four leaves that $T$ [displays](../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/displays-quartet.md) and for which all six numbers $\hat\theta$ between the leaves are at least $t$.

So above the value $\delta(1+y)/(1-y)$ no split in $Q_t$ is wrong, and a split that $T$ displays is missing only if one of its six numbers is less than $t$.

## Depends on

- [Unrooted binary phylogenetic tree](../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/unrooted-binary-tree.md)
- [Tree displaying a quartet](../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/displays-quartet.md)

## Proof depends on

- [Unique paths in a tree](../../../../GraphTheory/paths-cycles-connectivity/reachability-and-connectedness/exists-unique-path.md), for the paths between the leaves
- [The induced quartet tree is well defined](../../splits-and-quartets/quartet-support-and-determination-of-trees-by-qu/exists-unique-induces.md) and [Displaying a quartet is inducing the family of its two pairs](../../splits-and-quartets/quartet-support-and-determination-of-trees-by-qu/displays-quartet-iff-induces.md): $T$ displays exactly one of the three splits of four leaves

## Expansion

Find a place in the literature on quartet methods for the statement, and cite it with an exact locator.

## Sources

- P. L. Erdős, M. A. Steel, L. A. Székely and T. J. Warnow, "A few logs suffice to build (almost) all trees (I)", *Random Struct. Algorithms* 14 (1999), 153–184, <https://doi.org/10.1002/(sici)1098-2418(199903)14:2%3C153::aid-rsa3%3E3.0.co;2-r>, Theorem 9 (not read; unverified): background, for the dyadic closure method.
- The statement and its proof are derived here.
