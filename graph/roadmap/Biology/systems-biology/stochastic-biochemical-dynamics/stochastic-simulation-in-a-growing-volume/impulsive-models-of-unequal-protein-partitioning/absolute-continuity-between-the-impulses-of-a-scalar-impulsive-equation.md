# Absolute continuity between the impulses of a scalar impulsive equation with a Lipschitz vector field

Let $g:\mathbb R\to\mathbb R$ be Lipschitz continuous on $U$, where either $U=\mathbb R$, or $g(0)=0$ and $U$ is $[0,\infty)$ or $(-\infty,0]$. Let $\varphi$ be the [flow](flow-of-a-scalar-autonomous-equation-on-an-admissible-domain.md) of $x'=g(x)$ on $U$: for $x\in U$, $\varphi_0(x)=x$, and for every real $t$ the value $\varphi_t(x)$ lies in $U$ and $\frac{d}{dt}\varphi_t(x)=g(\varphi_t(x))$. Let $\omega>0$ and $\alpha>-1$, and put $F(x)=(1+\alpha)\,\varphi_\omega(x)$, which maps $U$ into itself; $F^k$ is its $k$-th iterate. For $x_0\in U$ let

$$
X(t;x_0)=\varphi_{t-k\omega}\big(F^k(x_0)\big)\qquad\text{for } k\omega\le t<(k+1)\omega,\quad k=0,1,2,\dots
$$

This is the solution of the impulsive equation that starts at $x_0$; see [Existence of solutions of a scalar impulsive equation with a global flow](existence-of-solutions-of-a-scalar-impulsive-equation.md).

Let $X_0\in U$. Then for every integer $k\ge0$ and every $t$ with $k\omega\le t<(k+1)\omega$ the function $X(\cdot\,;X_0)$ is absolutely continuous on $[k\omega,t]$.

## Proof sketch

On $[k\omega,t]$ the function is $u\mapsto\varphi_{u-k\omega}(F^k(X_0))$. Its derivative $g(\varphi_{u-k\omega}(F^k(X_0)))$ is continuous, hence bounded on this compact interval. So the function is Lipschitz continuous there, and a Lipschitz continuous function is absolutely continuous.

## Sources

- Simon Girel and Fabien Crauste, "Existence and stability of periodic solutions of an impulsive differential equation and application to CD8 T-cell differentiation", arXiv:1803.01674 (2018), Section 2 (Definition 1, Proposition 1), <https://doi.org/10.48550/arXiv.1803.01674>. Published version: Journal of Mathematical Biology, Springer Verlag (Germany), 2018, pp.1-32.
