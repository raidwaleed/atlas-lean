# Approximate path products return a binary tree by its short quartets

Let $T$ be a binary tree with $n\ge4$ labelled leaves, let $0<x\le y<1$, and let each edge $e$ have a number $\theta(e)\in[x,y]$. Let $\theta_{ij}$ be the products of the $\theta(e)$ over the paths between the leaves. With the [depth](depth-and-short-quartets-of-a-binary-tree.md) of $T$ put

$$
D=2\operatorname{depth}(T)+3,\qquad \delta=\tfrac14\,(1-\sqrt y)\,x^D,\qquad t^*=x^D-\delta .
$$

Let $\hat\theta_{ij}=\hat\theta_{ji}$ be real numbers with $|\hat\theta_{ij}-\theta_{ij}|\le\delta$ for all pairs of different leaves, and let $Q_t$ for $t>0$ be the sets of splits that they define on the page on [splits from approximate path products](splits-from-approximate-path-products.md).

1. For $t\ge t^*$ all splits in $Q_t$ are displayed by $T$.
2. $Q_{t^*}$ contains the split that $T$ displays for each short quartet of $T$.
3. There is a largest $t$ among the positive numbers $\hat\theta_{ij}$ for which at most one binary tree with the leaves of $T$ displays all splits in $Q_t$. For this $t$ there is exactly one such tree, and it is $T$.

The rule in item 3 uses the numbers $\hat\theta_{ij}$ only. It does not use $x$, $y$ or the depth.

## Depends on

- [Splits of a binary tree from approximate path products](splits-from-approximate-path-products.md)
- [Depth and short quartets of a binary tree](depth-and-short-quartets-of-a-binary-tree.md)
- [Tree displaying a quartet](../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/displays-quartet.md)

## Proof depends on

- [Splits of a binary tree from approximate path products](splits-from-approximate-path-products.md)
- [Depth and short quartets of a binary tree](depth-and-short-quartets-of-a-binary-tree.md), for the length of the paths between the leaves of a short quartet
- [The short quartets determine a binary tree](short-quartets-determine-a-binary-tree.md)

## Expansion

Compare the rule with the search for the threshold in the dyadic closure method of the article cited below.

## Sources

- P. L. Erdős, M. A. Steel, L. A. Székely and T. J. Warnow, "A few logs suffice to build (almost) all trees (I)", *Random Struct. Algorithms* 14 (1999), 153–184, <https://doi.org/10.1002/(sici)1098-2418(199903)14:2%3C153::aid-rsa3%3E3.0.co;2-r>, Theorem 9 (not read; unverified): background, for the dyadic closure method.
- The statement and its proof are derived here.
