# Harmonic-measure comparison for the normalized FK-Ising primitive

Let $(\Omega_\diamond^\delta;a^\delta,b^\delta)$ be a simply connected discrete Dobrushin domain of mesh $\delta>0$ in an isoradial graph, with the boundary completion in Section 3.6 of Chelkak and Smirnov. Let $F^\delta$ be the critical FK-Ising fermionic observable normalized so that its real primitive $H^\delta=\operatorname{Im}\int^\delta (F^\delta)^2\,d^\delta z$ is $0$ on the completed boundary arc from $a^\delta$ to $b^\delta$ and $1$ on the other arc. Use the primal and dual vertex graphs of that completion, written $\Gamma$ and $\Gamma^*$, respectively. On each of these graphs let $\omega^\delta$ be the solution of the discrete Dirichlet problem with the same boundary values as $H^\delta$ on that graph.

If $u\in\Gamma$ and $w\in\Gamma^*$ are neighboring vertices in the domain, then

$$
\omega^\delta_{\Gamma^*}(w)\le H^\delta_{\Gamma^*}(w)
\le H^\delta_\Gamma(u)\le \omega^\delta_\Gamma(u).
$$

The inequalities involving harmonic measure compare functions on the same vertex graph. The middle inequality compares neighboring dual and primal vertices, not values at an identical point.

Consequently the primitive converges to the harmonic strip coordinate. Let $(\Omega;a,b)$ be a bounded simply connected planar domain with two distinct prime ends, and let $\Phi:\Omega\to\mathbb R\times(0,1)$ be a conformal bijection mapping $(a,b)$ to $(-\infty,+\infty)$; it is unique up to a real translation, so $\operatorname{Im}\Phi$ is determined. If the domains $(\Omega_\diamond^\delta;a^\delta,b^\delta)$, on isoradial graphs with a uniform angle bound, stay in a fixed disk (this page's own assumption) and converge to $(\Omega;a,b)$ in the Carathéodory sense as $\delta\downarrow0$, then $H^\delta$ converges uniformly on compact subsets of $\Omega$ to the harmonic function $\operatorname{Im}\Phi$. The reason is that on both vertex graphs $\omega^\delta$ converges there to the harmonic function with boundary values $0$ on the arc from $a$ to $b$ and $1$ on the other arc, which is $\operatorname{Im}\Phi$.

## Depends on

- [Discrete primitive of an s-holomorphic function](s-holomorphic-primitive-and-superharmonicity.md).
- [S-holomorphicity and discrete Riemann–Hilbert boundary values of the fermionic Ising observables](smirnov-fermionic-observable-s-holomorphicity.md).
- [Riemann mapping theorem](../../../Analysis/complex-analysis/geometric-function-theory/riemann-mapping-theorem/riemann-mapping-normalized.md)

## Proof depends on

- [Discrete primitive of an s-holomorphic function](s-holomorphic-primitive-and-superharmonicity.md)
- [S-holomorphicity and discrete Riemann–Hilbert boundary values of the fermionic Ising observables](smirnov-fermionic-observable-s-holomorphicity.md)
- [Harmonicity and uniform regularity of discrete holomorphic functions on isoradial graphs](discrete-holomorphic-harmonicity-and-beurling-regularity.md)

## Sources

- D. Chelkak and S. Smirnov, [*Universality in the 2D Ising model and conformal invariance of fermionic observables*](https://doi.org/10.1007/s00222-011-0371-2), *Invent. Math.* 189 (2012), 515–580, §3.6 for boundary completion, and §4, proof of Theorem 4.3, the displayed harmonic-measure comparison after the limit of (4.2); read in [arXiv:0910.2045v2](https://arxiv.org/abs/0910.2045v2).
