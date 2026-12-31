# Exactness of the standard complex of continuous bounded cochains

Let $G$ be a locally compact second countable Hausdorff group and $V$ a [Banach $G$-module](banach-g-module-and-coefficient-module.md), whose action need not be continuous. For $n\ge0$ let $C_{\mathrm b}(G^{n+1},V)$ be the Banach $G$-module of [continuous bounded maps](continuous-bounded-cohomology-of-locally-compact-groups.md) $G^{n+1}\to V$ with the supremum norm, the action $(g\cdot f)(g_0,\dots,g_n)=g\cdot f(g^{-1}g_0,\dots,g^{-1}g_n)$ and the homogeneous coboundary $\delta^n$. Let $\varepsilon:V\to C_{\mathrm b}(G,V)$ map $v$ to the constant function $v$. Then the complex

$$
0\longrightarrow V\xrightarrow{\ \varepsilon\ }C_{\mathrm b}(G,V)\xrightarrow{\ \delta^0\ }C_{\mathrm b}(G^2,V)\xrightarrow{\ \delta^1\ }\cdots
$$

is exact. The maps $h^0f=f(e)$ and $(h^nf)(g_1,\dots,g_n)=f(e,g_1,\dots,g_n)$ for $n\ge1$, where $e$ is the identity of $G$, have norm at most $1$ and satisfy, with $\delta^{-1}=\varepsilon$,

$$
h^0\varepsilon=\mathrm{id}_V,\qquad \delta^{n-1}h^n+h^{n+1}\delta^n=\mathrm{id}\quad(n\ge0).
$$

The maps $h^n$ do not always send vectors with a continuous orbit map to such vectors. For $G=\mathbb R$ and $V=\mathbb R$ with the trivial action, the function $f(x,y)=\sin((x-y)^2)$ is invariant, but $(h^1f)(y)=\sin(y^2)$ is not uniformly continuous, so its orbit map is not continuous.

## Depends on

- [Banach G-module and coefficient module](banach-g-module-and-coefficient-module.md)
- [Continuous bounded cohomology of a locally compact group](continuous-bounded-cohomology-of-locally-compact-groups.md), for the cochains, the action and the coboundary

## Proof depends on

None.

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- Nicolas Monod, *Continuous Bounded Cohomology of Locally Compact Groups*, Lecture Notes in Mathematics, vol. 1758, Springer (2001), [DOI 10.1007/b80626](https://doi.org/10.1007/b80626) (not read; unverified): background, for the standard resolution.
- The statement in this form and its proof are derived here.
