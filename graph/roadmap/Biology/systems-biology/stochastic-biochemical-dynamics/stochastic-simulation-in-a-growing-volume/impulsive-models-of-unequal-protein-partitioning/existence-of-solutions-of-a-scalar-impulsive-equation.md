# Existence of solutions of a scalar impulsive equation with a global flow

Let $g:\mathbb R\to\mathbb R$ and $U\subseteq\mathbb R$, where either $U=\mathbb R$, or $g(0)=0$ and $U$ is $[0,\infty)$ or $(-\infty,0]$. Let $\varphi$ be a flow of $x'=g(x)$ on $U$: for $x\in U$, $\varphi_0(x)=x$, and for every real $t$ the value $\varphi_t(x)$ lies in $U$ and $\frac{d}{dt}\varphi_t(x)=g(\varphi_t(x))$. Let $\omega>0$ and $\alpha>-1$, and put $F(x)=(1+\alpha)\,\varphi_\omega(x)$, which maps $U$ into itself; $F^k$ is its $k$-th iterate. For $x_0\in U$ let

$$
X(t;x_0)=\varphi_{t-k\omega}\big(F^k(x_0)\big)\qquad\text{for } k\omega\le t<(k+1)\omega,\quad k=0,1,2,\dots
$$

Then for every $x_0\in U$ the function $X(\cdot\,;x_0)$ is a [solution of the impulsive equation](solutions-of-a-scalar-differential-equation-with-periodic-impulses.md) on $[0,\infty)$ with values in $U$ and $X(0;x_0)=x_0$.

A flow exists when $g$ is Lipschitz continuous on $U$; see [Global flow of a scalar autonomous equation with a Lipschitz vector field on an admissible domain](flow-of-a-scalar-autonomous-equation-on-an-admissible-domain.md). See [Uniqueness of solutions of a scalar impulsive equation with a Lipschitz vector field](uniqueness-of-solutions-of-a-scalar-impulsive-equation.md) for the uniqueness.

## Proof sketch

Between the impulse times $X(\cdot\,;x_0)$ is a piece of a flow line, so it solves $x'=g(x)$, stays in $U$ and is right-continuous at $k\omega$. Its left limit at $k\omega$, $k\ge1$, is $\varphi_\omega(F^{k-1}(x_0))$, and its value there is $F^k(x_0)=(1+\alpha)\,\varphi_\omega(F^{k-1}(x_0))$, which is $(1+\alpha)$ times this limit.

## Sources

- Simon Girel and Fabien Crauste, "Existence and stability of periodic solutions of an impulsive differential equation and application to CD8 T-cell differentiation", arXiv:1803.01674 (2018), Section 2 (Proposition 1), <https://doi.org/10.48550/arXiv.1803.01674>. Published version: Journal of Mathematical Biology, Springer Verlag (Germany), 2018, pp.1-32.
