# Smallest period of a nonconstant periodic solution of a scalar impulsive equation

Let $g:\mathbb R\to\mathbb R$ be Lipschitz continuous on $U$, where either $U=\mathbb R$, or $g(0)=0$ and $U$ is $[0,\infty)$ or $(-\infty,0]$. Let $\varphi$ be the [flow](flow-of-a-scalar-autonomous-equation-on-an-admissible-domain.md) of $x'=g(x)$ on $U$: for $x\in U$, $\varphi_0(x)=x$, and for every real $t$ the value $\varphi_t(x)$ lies in $U$ and $\frac{d}{dt}\varphi_t(x)=g(\varphi_t(x))$. Let $\omega>0$ and $\alpha>-1$, and put $F(x)=(1+\alpha)\,\varphi_\omega(x)$, which maps $U$ into itself; $F^k$ is its $k$-th iterate. For $x_0\in U$ let

$$
X(t;x_0)=\varphi_{t-k\omega}\big(F^k(x_0)\big)\qquad\text{for } k\omega\le t<(k+1)\omega,\quad k=0,1,2,\dots
$$

This is the solution of the impulsive equation that starts at $x_0$; see [Existence of solutions of a scalar impulsive equation with a global flow](existence-of-solutions-of-a-scalar-impulsive-equation.md).

Let $X_0\in U$, and write $X(t)=X(t;X_0)$. Suppose that $X$ is periodic, that is, there is $P>0$ with $X(t+P)=X(t)$ for every $t\ge0$, and that $X(t)\ne X(0)$ for some $t\ge0$. Then $\omega$ is the smallest $P>0$ with $X(t+P)=X(t)$ for every $t\ge0$.

## Proof sketch

A periodic solution satisfies $F(X_0)=X_0$, by [Periodic solutions of a scalar impulsive differential equation](periodic-solutions-of-a-scalar-impulsive-differential-equation.md), so $\omega$ is a period. Since $X$ is not constant, $g(X_0)\ne0$: otherwise $\varphi_t(X_0)=X_0$ for every $t$, and $X$ would be constant. So $t\mapsto\varphi_t(X_0)$ is strictly monotone, and $X(t)\ne X(0)$ for $0<t<\omega$. Hence no $P$ with $0<P<\omega$ is a period.

## Sources

- Simon Girel and Fabien Crauste, "Existence and stability of periodic solutions of an impulsive differential equation and application to CD8 T-cell differentiation", arXiv:1803.01674 (2018), Section 2 (Proposition 3), <https://doi.org/10.48550/arXiv.1803.01674>. Published version: Journal of Mathematical Biology, Springer Verlag (Germany), 2018, pp.1-32.
