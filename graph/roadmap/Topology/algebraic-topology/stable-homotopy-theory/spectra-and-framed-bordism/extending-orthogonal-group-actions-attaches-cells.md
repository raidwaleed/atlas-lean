# Extending a based O(m)-space to a larger orthogonal group attaches cells

All spaces are compactly generated and weak Hausdorff, and $\mathcal C_d$ is the class of inclusions built from cells of dimension at least $d$, as on the page on [attaching high cells](../../homotopy-theory/higher-homotopy-groups/attaching-high-cells-gives-an-n-connected-pair.md). For $1\le m\le q$ let $O(m)\subseteq O(q)$ act on the first $m$ coordinates, so that it fixes the last $q-m$ coordinates. For a based $O(m)$-space $Z$ put $E_{m,q}(Z)=O(q)_+\wedge_{O(m)}Z$, with the map $\eta\colon Z\to E_{m,q}(Z)$, $z\mapsto[1,z]$.

1. Let $k\ge1$ and let $Z$ be a based $O(k)$-space. For $u\in S^{k-1}$ let $\rho_u\in O(k)$ be the reflection in the hyperplane orthogonal to $u$. Then $\eta\colon Z\to E_{k,k+1}(Z)$ is a closed inclusion, and $E_{k,k+1}(Z)$ is obtained from $Z$ by attaching $D^k_+\wedge Z$ along the map $S^{k-1}_+\wedge Z\to Z$, $(u,z)\mapsto\rho_u z$.
2. Let $Y'\to Y$ be a map of based $O(m)$-spaces whose underlying map of based spaces is an inclusion in $\mathcal C_d$. Then $E_{m,q}(Y')\to E_{m,q}(Y)$ lies in $\mathcal C_d$, and the map $E_{m,q}(Y')\cup_{Y'}Y\to E_{m,q}(Y)$ lies in $\mathcal C_{m+d}$. In particular, if $*\to Y$ lies in $\mathcal C_d$, then $\eta\colon Y\to E_{m,q}(Y)$ lies in $\mathcal C_{m+d}$.

The cells of $Y$ in item 2 need not be compatible with the action of $O(m)$.

## Depends on

- [Attaching cells of dimension greater than n to a space gives an n-connected pair](../../homotopy-theory/higher-homotopy-groups/attaching-high-cells-gives-an-n-connected-pair.md), for the classes $\mathcal C_d$
- [Smash product of based spaces](../smash-product-of-based-spaces.md)

## Proof depends on

- [Attaching cells of dimension greater than n to a space gives an n-connected pair](../../homotopy-theory/higher-homotopy-groups/attaching-high-cells-gives-an-n-connected-pair.md), items 1 and 2

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- The statement and its proof are derived here.
