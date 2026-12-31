# The module of continuous bounded cochains is relatively injective

Let $G$ be a locally compact second countable Hausdorff group and $V$ a [Banach $G$-module](banach-g-module-and-coefficient-module.md), whose action need not be continuous. For $n\ge0$ let $C_{\mathrm b}(G^{n+1},V)$ be the Banach $G$-module of [continuous bounded maps](continuous-bounded-cohomology-of-locally-compact-groups.md) $G^{n+1}\to V$ with the supremum norm, the action $(g\cdot f)(g_0,\dots,g_n)=g\cdot f(g^{-1}g_0,\dots,g^{-1}g_n)$. Then $C_{\mathrm b}(G^{n+1},V)$ is [relatively injective](relatively-injective-banach-g-module-and-strong-resolution.md).

More precisely, let $\iota:A\to B$ be an injective admissible $G$-morphism of continuous Banach $G$-modules, let $\sigma:B\to A$ be a continuous linear map with $\sigma\iota=\mathrm{id}_A$ and $\|\sigma\|\le1$, and let $\alpha:A\to C_{\mathrm b}(G^{n+1},V)$ be a $G$-morphism. Then

$$
\beta(b)(g_0,\dots,g_n)=\alpha\bigl(g_0\,\sigma(g_0^{-1}b)\bigr)(g_0,\dots,g_n)\qquad(b\in B)
$$

defines a $G$-morphism $\beta:B\to C_{\mathrm b}(G^{n+1},V)$ with $\beta\iota=\alpha$ and $\|\beta\|\le\|\alpha\|$.

## Depends on

- [Banach G-module and coefficient module](banach-g-module-and-coefficient-module.md)
- [Continuous bounded cohomology of a locally compact group](continuous-bounded-cohomology-of-locally-compact-groups.md), for the cochains, the action and the coboundary
- [Relatively injective Banach G-module and strong resolution](relatively-injective-banach-g-module-and-strong-resolution.md)

## Proof depends on

- [Is Admissible iff exists left Inverse](is-admissible-iff-exists-left-inverse.md), for the left inverse of an injective admissible morphism

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- Nicolas Monod, *Continuous Bounded Cohomology of Locally Compact Groups*, Lecture Notes in Mathematics, vol. 1758, Springer (2001), [DOI 10.1007/b80626](https://doi.org/10.1007/b80626) (not read; unverified): background, for the standard resolution.
- The statement in this form and its proof are derived here.
