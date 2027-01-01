# Bijectivity of the time maps of a scalar flow with a Lipschitz vector field

Let $U\subseteq\mathbb R$, and let $g:\mathbb R\to\mathbb R$ be Lipschitz continuous on $U$. Let $\varphi$ be a flow of $x'=g(x)$ on $U$: for $x\in U$, $\varphi_0(x)=x$, and for every real $t$ the value $\varphi_t(x)$ lies in $U$ and $\frac{d}{dt}\varphi_t(x)=g(\varphi_t(x))$.

Then for every real $t$ the time map $x\mapsto\varphi_t(x)$ is a bijection from $U$ onto $U$.

See [Global flow of a scalar autonomous equation with a Lipschitz vector field on an admissible domain](flow-of-a-scalar-autonomous-equation-on-an-admissible-domain.md) for the existence of a flow, and [Strict monotonicity of the time maps of a scalar flow with a Lipschitz vector field](time-maps-of-a-scalar-flow-are-strictly-increasing.md) for the order.

## Proof sketch

By uniqueness of solutions, $\varphi_{-t}(\varphi_t(x))=x$ and $\varphi_t(\varphi_{-t}(x))=x$ for every $x\in U$. So $\varphi_{-t}$ is the inverse of $\varphi_t$ on $U$.

## Sources

- Simon Girel and Fabien Crauste, "Existence and stability of periodic solutions of an impulsive differential equation and application to CD8 T-cell differentiation", arXiv:1803.01674 (2018), Section 3, <https://doi.org/10.48550/arXiv.1803.01674>. Published version: Journal of Mathematical Biology, Springer Verlag (Germany), 2018, pp.1-32.
