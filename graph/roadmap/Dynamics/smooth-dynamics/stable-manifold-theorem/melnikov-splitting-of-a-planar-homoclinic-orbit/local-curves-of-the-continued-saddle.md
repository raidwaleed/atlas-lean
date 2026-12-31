# Local stable and unstable curves of the continued saddle of a periodic forcing

Let $U\subseteq\mathbb R^2$ be open, $f:U\to\mathbb R^2$ smooth, $f(p)=0$, and let $Df(p)$ have eigenvalues $\lambda_s<0<\lambda_u$. Let $T=2\pi$ and let $g:(\mathbb R/T\mathbb Z)\times U\times(-\delta,\delta)\to\mathbb R^2$ be smooth. For $t_0\in\mathbb R/T\mathbb Z$ let $P=P_{t_0,\varepsilon}$ be the map that sends $x$ to the value at $s=T$ of the solution of $\dot x=f(x)+\varepsilon g(s-t_0,x,\varepsilon)$ with the value $x$ at $s=0$, for all $x$ for which this solution exists on $[0,T]$. Its inverse $P^{-1}$ sends $x$ to the value at $s=-T$ of the solution with the value $x$ at $s=0$.

There are $\varepsilon_1>0$, a neighbourhood $V$ of $p$, numbers $r>0$ and $0<m<1$, and smooth maps $S^s,S^u:(-r,r)\times(\mathbb R/T\mathbb Z)\times(-\varepsilon_1,\varepsilon_1)\to U$ such that the following holds for all $t_0$ and all $|\varepsilon|<\varepsilon_1$.

1. $P$ is defined on $V$ and has exactly one fixed point $q_0(t_0,\varepsilon)$ in $V$. It depends smoothly on $(t_0,\varepsilon)$, it is $p$ for $\varepsilon=0$, and it is a hyperbolic saddle.
2. $S^s(0;t_0,\varepsilon)=S^u(0;t_0,\varepsilon)=q_0(t_0,\varepsilon)$, and $z\mapsto S^s(z;t_0,\varepsilon)$ and $z\mapsto S^u(z;t_0,\varepsilon)$ are injective immersions, tangent at $z=0$ to the contracting and to the expanding eigenline of $DP(q_0(t_0,\varepsilon))$.
3. $P(S^s(z;t_0,\varepsilon))=S^s(h^s(z;t_0,\varepsilon);t_0,\varepsilon)$ and $P^{-1}(S^u(z;t_0,\varepsilon))=S^u(h^u(z;t_0,\varepsilon);t_0,\varepsilon)$ with smooth functions $h^s,h^u$ and $|h^s|,|h^u|\le m|z|$.
4. There is a neighbourhood $V'=V'(t_0,\varepsilon)$ of $q_0(t_0,\varepsilon)$, which contains a ball around $p$ of a radius independent of $t_0$ and $\varepsilon$, such that $S^s((-r,r);t_0,\varepsilon)$ is the set of the $x\in V'$ with $P^k(x)\in V'$ for all $k\ge0$, and $S^u((-r,r);t_0,\varepsilon)$ is the set of the $x\in V'$ that have $P^{-k}(x)\in V'$ for all $k\ge0$.
5. There is a closed ball $D\subset U$ around $p$, independent of $t_0$ and $\varepsilon$, such that every solution whose value at $s=0$ is in $V'(t_0,\varepsilon)$ exists on $[-T,T]$ and stays in $D$ there.

For $\varepsilon=0$ the maps $S^s$ and $S^u$ do not depend on $t_0$.

## Depends on

- [Hyperbolic saddle](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/is-saddle.md)
- [Continuous differentiability on a set](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [The stable graph of a map depends smoothly on a parameter](stable-graph-with-a-smooth-parameter.md)
- [A smooth stable graph from forward orbits alone](../a-smooth-stable-graph-from-forward-orbits.md), for the orbits that stay near the fixed point
- [Smooth dependence on initial data](../../../../Analysis/ordinary-differential-equations/dependence-on-initial-data/cont-diff-on-solutions.md)
- [Implicit function theorem](../../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md), for the fixed point and the eigenlines

## Expansion

Compare the statement with the continuation of hyperbolic periodic orbits in the extended system in the book cited below.

## Related results

- [Parameter-dependent local charts for the stable and unstable manifolds of a periodic orbit](../phase-tracking-at-periodic-orbits/local-manifold-charts-for-a-parameter-family.md): the case of autonomous families in every dimension.

## Sources

- Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in Mathematics 140, American Mathematical Society, 2012, <https://doi.org/10.1090/gsm/140>; in the author's preliminary version, Theorem 12.10, p. 321 (not read; unverified): background, for the charts with parameters.
- The statement in this form and its proof are derived here.
