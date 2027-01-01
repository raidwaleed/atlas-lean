# Bounded solutions and periodic solutions of a scalar impulsive equation

Let $g:\mathbb R\to\mathbb R$ be Lipschitz continuous on $U$, where either $U=\mathbb R$, or $g(0)=0$ and $U$ is $[0,\infty)$ or $(-\infty,0]$. Let $\varphi$ be the [flow](flow-of-a-scalar-autonomous-equation-on-an-admissible-domain.md) of $x'=g(x)$ on $U$: for $x\in U$, $\varphi_0(x)=x$, and for every real $t$ the value $\varphi_t(x)$ lies in $U$ and $\frac{d}{dt}\varphi_t(x)=g(\varphi_t(x))$. Let $\omega>0$ and $\alpha>-1$, and put $F(x)=(1+\alpha)\,\varphi_\omega(x)$, which maps $U$ into itself; $F^k$ is its $k$-th iterate. For $x_0\in U$ let

$$
X(t;x_0)=\varphi_{t-k\omega}\big(F^k(x_0)\big)\qquad\text{for } k\omega\le t<(k+1)\omega,\quad k=0,1,2,\dots
$$

This is the solution of the impulsive equation that starts at $x_0$; see [Existence of solutions of a scalar impulsive equation with a global flow](existence-of-solutions-of-a-scalar-impulsive-equation.md).

Let $X_0\in U$, and suppose that $X(\cdot\,;X_0)$ is bounded on $[0,\infty)$. Then there is $Y_0\in U$ such that $X(t+\omega;Y_0)=X(t;Y_0)$ for every $t\ge0$ and

$$
X(t;X_0)-X(t;Y_0)\to0\qquad\text{as } t\to\infty .
$$

See [Long-time behavior of upward-moving solutions of a scalar impulsive equation](long-time-behavior-of-upward-moving-solutions-of-a-scalar-impulsive-equation.md) and [Long-time behavior of downward-moving solutions of a scalar impulsive equation](long-time-behavior-of-downward-moving-solutions-of-a-scalar-impulsive-equation.md) for the limit in terms of the fixed points of $F$.

## Proof sketch

An increasing map $F$ of a subset of $\mathbb R$ into itself has only monotone orbits: $x\le F(x)$ gives $F^k(x)\le F^{k+1}(x)$ for every $k$, and $F(x)\le x$ the opposite. So the sequence $F^k(X_0)$ is monotone. It is bounded, since $X(k\omega;X_0)=F^k(X_0)$, so it converges to a point $Y_0$ of the closed set $U$ with $F(Y_0)=Y_0$. The solution that starts at $Y_0$ has the period $\omega$. For $k\omega\le t<(k+1)\omega$ and a Lipschitz constant $C$ of $g$ on $U$, $|X(t;X_0)-X(t;Y_0)|\le e^{C\omega}\,|F^k(X_0)-Y_0|$, which tends to $0$.

## Sources

- Simon Girel and Fabien Crauste, "Existence and stability of periodic solutions of an impulsive differential equation and application to CD8 T-cell differentiation", arXiv:1803.01674 (2018), Section 2 (Proposition 2), <https://doi.org/10.48550/arXiv.1803.01674>. Published version: Journal of Mathematical Biology, Springer Verlag (Germany), 2018, pp.1-32.
