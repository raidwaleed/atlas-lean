# Compatible families of plaques form a foliation

Let $M$ be a closed Riemannian manifold, $E\subseteq TM$ a continuous subbundle of rank $d$ and $\varepsilon>0$. For every $x\in M$ let $p_x:\{a\in E(x):|a|<\varepsilon\}\to M$ be a smooth embedding with $p_x(0)=x$ whose derivative at $0$ is the inclusion $E(x)\to T_xM$. Suppose that $p_x(a)$ and all its derivatives in $a$ are continuous in $(x,a)$. For $0<r\le\varepsilon$ write

$$
P_r(x)=\{p_x(a):a\in E(x),\ |a|<r\}.
$$

Suppose that there is $\varepsilon_1\in(0,\varepsilon]$ with the following property: if $y\in P_{\varepsilon_1}(x)$, then

$$
P_{\varepsilon_1}(y)\subseteq P_\varepsilon(x)\qquad\text{and}\qquad P_{\varepsilon_1}(x)\subseteq P_\varepsilon(y).
$$

Then there is exactly one [continuous foliation of $M$ with smooth leaves](continuous-foliation-with-smooth-leaves.md) such that for every $x$ the set $P_{\varepsilon_1}(x)$, with the smooth structure given by $p_x$, is an open subset of the leaf through $x$. Its leaves are tangent to $E$. Two points $x,x'$ are in the same leaf if and only if there is a finite sequence $x=x_0,x_1,\dots,x_m=x'$ such that for each $i$ one of $x_i\in P_{\varepsilon_1}(x_{i+1})$ and $x_{i+1}\in P_{\varepsilon_1}(x_i)$ holds.

## Depends on

- [Continuous foliation with smooth leaves](continuous-foliation-with-smooth-leaves.md)

## Proof depends on

- [Inverse function theorem](../../../calculus-in-normed-spaces/inverse-function-theorem.md)

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- The statement in this form and its proof are derived here.
