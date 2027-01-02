# Strict monotonicity of the time maps of a scalar flow with a Lipschitz vector field

Let $U\subseteq\mathbb R$, and let $g:\mathbb R\to\mathbb R$ be Lipschitz continuous on $U$. Let $\varphi$ be a flow of $x'=g(x)$ on $U$: for $x\in U$, $\varphi_0(x)=x$, and for every real $t$ the value $\varphi_t(x)$ lies in $U$ and $\frac{d}{dt}\varphi_t(x)=g(\varphi_t(x))$.

Then for every real $t$ and all $x,y\in U$ with $x<y$ one has $\varphi_t(x)<\varphi_t(y)$.

See [Global flow of a scalar autonomous equation with a Lipschitz vector field on an admissible domain](flow-of-a-scalar-autonomous-equation-on-an-admissible-domain.md) for the existence of a flow, and [Bijectivity of the time maps of a scalar flow with a Lipschitz vector field](time-maps-of-a-scalar-flow-are-bijections.md) for the inverse of a time map.

## Proof sketch

The difference $\varphi_t(y)-\varphi_t(x)$ is continuous in $t$ and positive at $t=0$. If it were not positive at some time, it would be $0$ at some time, and by uniqueness of solutions $\varphi_t(x)$ and $\varphi_t(y)$ would agree for all $t$, also for $t=0$.

## Sources

- Simon Girel and Fabien Crauste, "Existence and stability of periodic solutions of an impulsive differential equation and application to CD8 T-cell differentiation", arXiv:1803.01674 (2018), Section 3, <https://doi.org/10.48550/arXiv.1803.01674>. Published version: Journal of Mathematical Biology, Springer Verlag (Germany), 2018, pp.1-32.
