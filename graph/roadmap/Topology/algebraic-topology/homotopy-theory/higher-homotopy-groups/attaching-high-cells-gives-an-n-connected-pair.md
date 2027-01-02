# Attaching cells of dimension greater than n to a space gives an n-connected pair

All spaces are compactly generated and weak Hausdorff. For an integer $d\ge0$ let $\mathcal C_d$ be the smallest class of closed inclusions of spaces that contains every homeomorphism and every inclusion $X'\to X$ in which $X$ is obtained from $X'$ by attaching a family of cells $D^j$, of dimensions $j\ge d$, along maps $S^{j-1}\to X'$ from their boundary spheres, and that is closed under composition and under countable sequential unions: if $X^0\to X^1\to\cdots$ all lie in $\mathcal C_d$, so does $X^0\to\bigcup_iX^i$, with the colimit topology.

1. If $X'\to X$ lies in $\mathcal C_d$ and $X'\to Y'$ is any map, then the pushout $Y'\to Y'\cup_{X'}X$ lies in $\mathcal C_d$. If $d'\le d$ then $\mathcal C_d\subseteq\mathcal C_{d'}$.
2. Let $k\ge0$, with $S^{-1}=\varnothing$, so that $S^{-1}_+$ is a point, and let $Z'\to Z$ be an inclusion of based spaces in $\mathcal C_d$. Then the inclusion $(S^{k-1}_+\wedge Z)\cup(D^k_+\wedge Z')\to D^k_+\wedge Z$ lies in $\mathcal C_{k+d}$.
3. Let $n\ge0$. If $X'\to X$ lies in $\mathcal C_{n+1}$, then $(X,X')$ is an [n-connected pair](n-connected-pair.md).

The space $X'$ is arbitrary, and the attaching maps need not be cellular in any sense.

## Depends on

- [n-connected pair of spaces](n-connected-pair.md)
- [Smash product of based spaces](../../stable-homotopy-theory/smash-product-of-based-spaces.md)

## Proof depends on

- [Compression criterion for relative homotopy classes](homotopy-compression-criterion.md), for the vanishing of the relative homotopy groups
- [Point-separating subalgebras are dense](../../../function-spaces/stone-weierstrass-theorem/point-separating-subalgebras-are-dense.md), the real Stone–Weierstrass theorem, for the polynomial approximation in item 3

## Related results

- [A CW pair (X, A) in which every cell of X − A has dimension greater than n is n-connected](cw-pair-high-cells-connected.md), the case of CW pairs

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- The statement and its proof are derived here.
