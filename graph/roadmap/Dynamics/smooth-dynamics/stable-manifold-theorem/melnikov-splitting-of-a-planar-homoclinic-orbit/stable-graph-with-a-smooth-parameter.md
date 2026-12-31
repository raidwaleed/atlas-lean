# The stable graph of a map depends smoothly on a parameter

Let $E_s,E_u$ be finite-dimensional real normed spaces, with the maximum norm on $E=E_s\times E_u$, and let $\Lambda\subseteq\mathbb R^d$ be open. Let $T(s,u)=(Ss,Uu)$ with $S$ linear and $U$ linear and invertible, and let $f:E\times\Lambda\to E$ be smooth with $f(0,\mu)=0$ for all $\mu\in\Lambda$. Suppose that there are $0<\kappa<1$ and $\delta\ge0$ such that $f(\cdot,\mu)$ is $\delta$-Lipschitz on $E$ for every $\mu\in\Lambda$ and

$$
\max\{(\|S\|+\delta)/\kappa,\ \|U^{-1}\|(\kappa+\delta)\}<1 .
$$

For $\mu\in\Lambda$ let $F_\mu=T+f(\cdot,\mu)$, and let $G_\mu:E_s\to E_u$ be the map whose graph consists of the points $x$ with $\sup_{n\ge0}\kappa^{-n}\|F_\mu^n(x)\|<\infty$, as on the page [A smooth stable graph from forward orbits alone](../a-smooth-stable-graph-from-forward-orbits.md). Then the map

$$
E_s\times\Lambda\to E_u,\qquad(a,\mu)\mapsto G_\mu(a),
$$

is smooth. The condition $f(0,\mu)=0$ says that the fixed point does not move with the parameter.

## Depends on

- [A smooth stable graph from forward orbits alone](../a-smooth-stable-graph-from-forward-orbits.md)
- [Continuous differentiability on a set](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [A smooth stable graph from forward orbits alone](../a-smooth-stable-graph-from-forward-orbits.md), for the contraction on weighted sequences
- [Regularity of operator inversion](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/regularity-of-operator-inversion.md)
- The implicit function theorem for $C^k$ maps between Banach spaces, as named on the page of the graph without a parameter

## Expansion

Give a page to the substitution of weighted sequences: for a smooth $f$ with $f(0,\mu)=0$ the map $((x_n)_n,\mu)\mapsto(f(x_n,\mu))_n$ is smooth between the spaces of sequences with the weight $\kappa^{-n}$.

## Sources

- Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in Mathematics 140, American Mathematical Society, 2012, <https://doi.org/10.1090/gsm/140>; in the author's preliminary version, Theorem 9.6, p. 260 (not read; unverified): background, for the dependence of stable manifolds on parameters.
- The statement in this form and its proof are derived here.
