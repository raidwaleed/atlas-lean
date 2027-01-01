# Attraction at the impulse times from the ratio of a point to its image under a positive time map

Let $g:\mathbb R\to\mathbb R$ be Lipschitz continuous on $U$, where either $U=\mathbb R$, or $g(0)=0$ and $U$ is $[0,\infty)$ or $(-\infty,0]$. Let $\varphi$ be the flow of $x'=g(x)$ on $U$: for $x\in U$, $\varphi_0(x)=x$, and for every real $t$ the value $\varphi_t(x)$ lies in $U$ and $\frac{d}{dt}\varphi_t(x)=g(\varphi_t(x))$. Let $\omega>0$ and $\alpha>-1$, and put $F(x)=(1+\alpha)\,\varphi_\omega(x)$, which maps $U$ into itself; $F^k$ is its $k$-th iterate. For $x_0\in U$ let

$$
X(t;x_0)=\varphi_{t-k\omega}\big(F^k(x_0)\big)\qquad\text{for } k\omega\le t<(k+1)\omega,\quad k=0,1,2,\dots
$$

By [Existence of solutions of a scalar impulsive equation with a global flow](existence-of-solutions-of-a-scalar-impulsive-equation.md), this function solves $X'=g(X)$ between the impulse times $\omega,2\omega,\dots$ and is multiplied by $1+\alpha$ at each of them; $X(k\omega;x_0)=F^k(x_0)$ is the value after the impulse.

For $x\in U$ with $\varphi_\omega(x)\ne0$ put $\Gamma_\omega(x)=\dfrac{x}{\varphi_\omega(x)}-1$.

Let $a<X_*<b$ be real numbers with $(a,b)\subseteq U$, and suppose that $\varphi_\omega(x)>0$ for every $x\in(a,b)$. Suppose that $\Gamma_\omega(x)<\alpha$ for every $x\in(a,X_*)$ and $\alpha<\Gamma_\omega(x)$ for every $x\in(X_*,b)$. Then for every $X_0\in(a,b)$ the sequence

$$
|X(k\omega;X_0)-X_*|,\qquad k=0,1,2,\dots,
$$

is nonincreasing and tends to $0$.

Since $F$ is continuous, the conditions give $F(X_*)=X_*$, so the solution that starts at $X_*$ has the period $\omega$, and $X(t;X_0)-X(t;X_*)\to0$ as $t\to\infty$; see [Long-time behavior of upward-moving solutions of a scalar impulsive equation](long-time-behavior-of-upward-moving-solutions-of-a-scalar-impulsive-equation.md) and [Long-time behavior of downward-moving solutions of a scalar impulsive equation](long-time-behavior-of-downward-moving-solutions-of-a-scalar-impulsive-equation.md). This is not part of the formal statement.

See [Repulsion at the impulse times from the ratio of a point to its image under a positive time map](repulsion-at-the-impulse-times-from-the-function-gamma.md) for the opposite signs. See [Attraction at the impulse times of a scalar impulsive equation](attraction-at-the-impulse-times-of-a-scalar-impulsive-equation.md) for a condition without $\Gamma_\omega$, which also applies where $\varphi_\omega$ is not positive. See [Periodic solutions of a scalar impulsive differential equation](periodic-solutions-of-a-scalar-impulsive-differential-equation.md) for the periodic solutions: where $\varphi_\omega(x)\ne0$, the solution that starts at $x$ is periodic if and only if $\Gamma_\omega(x)=\alpha$; the case $\varphi_\omega(x)=0$ is treated there too.

## Proof sketch

Since $F(x)-x=\varphi_\omega(x)\,(\alpha-\Gamma_\omega(x))$ and $\varphi_\omega>0$ on $(a,b)$, the difference $F(x)-x$ has the sign of $\alpha-\Gamma_\omega(x)$ there. So the conditions are those of [Attraction at the impulse times of a scalar impulsive equation](attraction-at-the-impulse-times-of-a-scalar-impulsive-equation.md).

## Sources

- Simon Girel and Fabien Crauste, "Existence and stability of periodic solutions of an impulsive differential equation and application to CD8 T-cell differentiation", arXiv:1803.01674 (2018), Section 3 (Definition 3, Remark 3), <https://doi.org/10.48550/arXiv.1803.01674>. Published version: Journal of Mathematical Biology, Springer Verlag (Germany), 2018, pp.1-32.
