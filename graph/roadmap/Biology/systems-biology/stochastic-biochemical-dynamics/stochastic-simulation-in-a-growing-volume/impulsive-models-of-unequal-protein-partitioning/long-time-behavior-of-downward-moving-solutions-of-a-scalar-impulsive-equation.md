# Long-time behavior of downward-moving solutions of a scalar impulsive equation

Let $g:\mathbb R\to\mathbb R$ be Lipschitz continuous on $U$, where either $U=\mathbb R$, or $g(0)=0$ and $U$ is $[0,\infty)$ or $(-\infty,0]$. Let $\varphi$ be the flow of $x'=g(x)$ on $U$: for $x\in U$, $\varphi_0(x)=x$, and for every real $t$ the value $\varphi_t(x)$ lies in $U$ and $\frac{d}{dt}\varphi_t(x)=g(\varphi_t(x))$. Let $\omega>0$ and $\alpha>-1$, and put $F(x)=(1+\alpha)\,\varphi_\omega(x)$, which maps $U$ into itself; $F^k$ is its $k$-th iterate. For $x_0\in U$ let

$$
X(t;x_0)=\varphi_{t-k\omega}\big(F^k(x_0)\big)\qquad\text{for } k\omega\le t<(k+1)\omega,\quad k=0,1,2,\dots
$$

By [Existence of solutions of a scalar impulsive equation with a global flow](existence-of-solutions-of-a-scalar-impulsive-equation.md), this function solves $X'=g(X)$ between the impulse times $\omega,2\omega,\dots$ and is multiplied by $1+\alpha$ at each of them; $X(k\omega;x_0)=F^k(x_0)$ is the value after the impulse.

Let $X_0\in U$ satisfy $F(X_0)<X_0$, that is, $X(\omega;X_0)<X(0;X_0)$: the value after the first impulse is smaller than the initial value. Let $K^-$ be the set of all $y\in U$ with $y<X_0$ and $F(y)=y$.

- If $K^-$ is nonempty, then it has a greatest element $Y$, the solution started at $Y$ satisfies $X(t+\omega;Y)=X(t;Y)$ for every $t\ge0$, and $X(t;X_0)-X(t;Y)\to0$ as $t\to\infty$.
- If $K^-$ is empty, then $X(t;X_0)\to-\infty$ as $t\to\infty$.

See [Long-time behavior of upward-moving solutions of a scalar impulsive equation](long-time-behavior-of-upward-moving-solutions-of-a-scalar-impulsive-equation.md) for the case $X_0<F(X_0)$. See [Periodic solutions of a scalar impulsive differential equation](periodic-solutions-of-a-scalar-impulsive-differential-equation.md) for the case $F(X_0)=X_0$.

## Proof sketch

The map $F$ is continuous and strictly increasing on $U$, so $F(X_0)<X_0$ makes the sequence $F^k(X_0)$ strictly decreasing. If $y\in K^-$, then every term of the sequence lies above $y$. The sequence then converges, its limit lies in the closed set $U$ and is a fixed point of $F$, and this limit is the greatest element $Y$ of $K^-$. For $0\le s<\omega$ and a Lipschitz constant $C$ of $g$ on $U$, $|\varphi_s(F^k(X_0))-\varphi_s(Y)|\le e^{C\omega}|F^k(X_0)-Y|$, which gives the convergence between the impulse times. If $K^-$ is empty, a bounded sequence would converge to an element of $K^-$, so the sequence tends to $-\infty$. For a fixed $c\in U$ and $0\le s<\omega$, $|\varphi_s(F^k(X_0))-\varphi_s(c)|\ge e^{-C\omega}|F^k(X_0)-c|$, and $\varphi_s(c)$ is bounded for these $s$; as each $\varphi_s$ is increasing, $X(t;X_0)\to-\infty$.

## Sources

- Simon Girel and Fabien Crauste, "Existence and stability of periodic solutions of an impulsive differential equation and application to CD8 T-cell differentiation", arXiv:1803.01674 (2018), Section 3 (Lemma 3), <https://doi.org/10.48550/arXiv.1803.01674>. Published version: Journal of Mathematical Biology, Springer Verlag (Germany), 2018, pp.1-32.
