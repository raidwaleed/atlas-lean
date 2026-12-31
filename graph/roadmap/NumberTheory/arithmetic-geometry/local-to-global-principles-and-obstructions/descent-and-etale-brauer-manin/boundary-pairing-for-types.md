# Pairing the obstruction to a torsor type with locally trivial character classes

Let $X$ be smooth, proper and geometrically integral over a number field $K$, with $X(\mathbb A_K)\ne\varnothing$. Write $\Gamma=\operatorname{Gal}(\bar K/K)$ and $\bar X=X\times_K\bar K$. Let $S$ be a $K$-group of multiplicative type. Write $\mathrm{D}^j$ for the kernel of localization at all places. Use the perfect Poitou–Tate pairing of finite groups

$$
\mathrm{D}^2(K,S)\times\mathrm{D}^1(K,\widehat S)\longrightarrow\mathbb Q/\mathbb Z
$$

defined by the compactly supported cup product in Harari and Skorobogatov, with the degree-two class first. For any $\Gamma$-map $\lambda:\widehat S\to\operatorname{Pic}(\bar X)$, not assumed to be realized by a torsor, the type boundary $\partial\lambda$ lies in $\mathrm{D}^2(K,S)$ and

$$
\langle\partial\lambda,a\rangle_{\mathrm{PT}}=i_X(\lambda_*a)
\qquad (a\in\mathrm{D}^1(K,\widehat S)).
$$

Here $i_X$ evaluates the locally constant algebraic Brauer class corresponding to $\lambda_*a$.

## Depends on

- [The type of a torsor under a group of multiplicative type](torsor-character-type.md)
- [The fundamental exact sequence for torsor types](type-exact-sequence.md)
- [Tate–Shafarevich groups of Galois modules](../../../algebraic-number-theory/galois-representations/galois-cohomology-of-number-fields/tate-shafarevich-groups.md), taking all places
- [Evaluation of locally constant algebraic Brauer classes](locally-constant-brauer-evaluation.md)
- [The compactly supported Poitou–Tate pairing for a group of multiplicative type](compactly-supported-poitou-tate-pairing.md)

## Proof depends on

- [Local points make the boundary of a type locally trivial](type-boundary-locally-trivial.md), for $\partial\lambda\in\mathrm{D}^2(K,S)$

## Expansion

The local splitting given by the local points, and the pairing, have pages. It remains to give pages for the global comparison: spread $X$, $S$ and $\lambda$ out over a non-empty open subset $U$ of $\operatorname{Spec}\mathcal O_K$, so that the boundary of the spread-out type lifts $\partial\lambda$, and compare the trace of the cup product with Brauer evaluation (Harari and Szamuely's formula for $i_X$ as a compactly supported cup product). Keep the same convention for the boundary and the trace throughout.

## Sources

- D. Harari and A. N. Skorobogatov, [*Descent theory for open varieties*](https://arxiv.org/pdf/1012.1765v1), London Mathematical Society Lecture Note Series **405** (2013), 250–279. Locations in arXiv:1012.1765v1: remark 2 on p. 6, the pairing on pp. 17–18 and Theorem 3.5 with its proof on pp. 18–19.
- D. Harari and T. Szamuely, *Local-global principles for 1-motives*, Duke Math. J. **143** (2008), 531–557, Proposition 3.3, for the formula for $i_X$ as a cup product (not read; unverified).
