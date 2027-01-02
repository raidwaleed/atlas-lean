# The standard complex is a relatively injective strong resolution

Let $G$ be a locally compact second countable Hausdorff group, as on the pages that define the modules and resolutions used here, and $V$ a [Banach $G$-module](banach-g-module-and-coefficient-module.md), not necessarily continuous. For $n\ge0$ let $C_{\mathrm b}(G^{n+1},V)$ be the Banach $G$-module of [continuous bounded maps](continuous-bounded-cohomology-of-locally-compact-groups.md) $G^{n+1}\to V$ with the supremum norm, the action $(g\cdot f)(g_0,\dots,g_n)=g\cdot f(g^{-1}g_0,\dots,g^{-1}g_n)$ and the homogeneous coboundary $\delta^n$, and let $\varepsilon\colon V\to C_{\mathrm b}(G,V)$ map $v$ to the constant function $v$. Then

$$
0\longrightarrow V\xrightarrow{\ \varepsilon\ }C_{\mathrm b}(G,V)\xrightarrow{\ \delta^0\ }C_{\mathrm b}(G^2,V)\xrightarrow{\ \delta^1\ }\cdots
$$

is a [relatively injective strong resolution](relatively-injective-banach-g-module-and-strong-resolution.md) of $V$:

1. the augmented complex is exact;
2. every $C_{\mathrm b}(G^{n+1},V)$ is relatively injective;
3. its subcomplex of continuous vectors is an admissible resolution of the continuous vectors of $V$.

## Depends on

- [Banach G-module and coefficient module](banach-g-module-and-coefficient-module.md)
- [Continuous bounded cohomology of a locally compact group](continuous-bounded-cohomology-of-locally-compact-groups.md)
- [Relatively injective Banach G-module and strong resolution](relatively-injective-banach-g-module-and-strong-resolution.md)

## Proof depends on

- [Exactness of the standard complex of continuous bounded cochains](exactness-of-the-standard-complex.md), for 1
- [The module of continuous bounded cochains is relatively injective](continuous-bounded-cochains-are-relatively-injective.md), for 2
- [The continuous vectors of the standard complex form an admissible resolution](averaged-contracting-homotopy-on-continuous-vectors.md), for 3

## Expansion

The three items have a page each, listed above; the third one uses a contracting homotopy obtained by averaging against a compactly supported probability density for Haar measure. It remains to compare the statement with the cited work, in particular its hypotheses on $G$.

## Sources

- Nicolas Monod, *Continuous Bounded Cohomology of Locally Compact Groups*, Lecture Notes in Mathematics, vol. 1758, Springer (2001), [DOI 10.1007/b80626](https://doi.org/10.1007/b80626), for the standard resolution.
- The statement in this form and its proof are derived here.
