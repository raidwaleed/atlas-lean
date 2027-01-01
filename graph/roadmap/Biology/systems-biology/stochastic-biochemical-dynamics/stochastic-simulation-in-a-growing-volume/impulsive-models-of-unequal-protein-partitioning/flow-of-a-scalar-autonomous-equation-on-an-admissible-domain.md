# Global flow of a scalar autonomous equation with a Lipschitz vector field on an admissible domain

Let $g:\mathbb R\to\mathbb R$ be Lipschitz continuous on $U$, where either $U=\mathbb R$, or $g(0)=0$ and $U$ is $[0,\infty)$ or $(-\infty,0]$ (such a $U$ is called an *admissible domain* for $g$). Then the equation $x'=g(x)$ has a flow on $U$: there is a map $\varphi:\mathbb R\times\mathbb R\to\mathbb R$, written $\varphi_t(x)$, such that for every $x\in U$

- $\varphi_0(x)=x$;
- $\varphi_t(x)\in U$ for every real $t$;
- $t\mapsto\varphi_t(x)$ is differentiable at every real $t$, with $\frac{d}{dt}\varphi_t(x)=g(\varphi_t(x))$.

So for every $x\in U$ there is a solution that starts at $x$, exists for all real times and stays in $U$.

See [Periodic solutions of a scalar impulsive differential equation](periodic-solutions-of-a-scalar-impulsive-differential-equation.md) for the impulsive equation that is solved by means of this flow. See [Uniqueness of the flow of a scalar autonomous equation with a Lipschitz vector field](uniqueness-of-the-flow-of-a-scalar-autonomous-equation.md) for the uniqueness, and [Nonnegative multiples of points of an admissible domain of a scalar autonomous equation](admissible-domains-are-stable-under-nonnegative-multiples.md) for impulses that multiply by a nonnegative constant.

## Proof sketch

For $U=\mathbb R$ this is global existence for a Lipschitz continuous right-hand side. If $U=[0,\infty)$, replace $g$ by $\widetilde g(x)=g(\max(x,0))$, which is Lipschitz continuous on $\mathbb R$ with the same constant and agrees with $g$ on $U$. The equation $x'=\widetilde g(x)$ has a flow on $\mathbb R$, and $0$ is a constant solution, since $g(0)=0$. By uniqueness, a solution that starts at a point $x>0$ is never $0$, so it stays positive for all times and solves $x'=g(x)$. The case $U=(-\infty,0]$ is the same with $\min(x,0)$.

## Sources

- Simon Girel and Fabien Crauste, "Existence and stability of periodic solutions of an impulsive differential equation and application to CD8 T-cell differentiation", arXiv:1803.01674 (2018), Section 2 (Proposition 1), <https://doi.org/10.48550/arXiv.1803.01674>. Published version: Journal of Mathematical Biology, Springer Verlag (Germany), 2018, pp.1-32.
