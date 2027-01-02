# Repulsion at the impulse times of a scalar impulsive equation

Let $g:\mathbb R\to\mathbb R$ be Lipschitz continuous on $U$, where either $U=\mathbb R$, or $g(0)=0$ and $U$ is $[0,\infty)$ or $(-\infty,0]$. Let $\varphi$ be the flow of $x'=g(x)$ on $U$: for $x\in U$, $\varphi_0(x)=x$, and for every real $t$ the value $\varphi_t(x)$ lies in $U$ and $\frac{d}{dt}\varphi_t(x)=g(\varphi_t(x))$. Let $\omega>0$ and $\alpha>-1$, and put $F(x)=(1+\alpha)\,\varphi_\omega(x)$, which maps $U$ into itself; $F^k$ is its $k$-th iterate. For $x_0\in U$ let

$$
X(t;x_0)=\varphi_{t-k\omega}\big(F^k(x_0)\big)\qquad\text{for } k\omega\le t<(k+1)\omega,\quad k=0,1,2,\dots
$$

By [Existence of solutions of a scalar impulsive equation with a global flow](existence-of-solutions-of-a-scalar-impulsive-equation.md), this function solves $X'=g(X)$ between the impulse times $\omega,2\omega,\dots$ and is multiplied by $1+\alpha$ at each of them; $X(k\omega;x_0)=F^k(x_0)$ is the value after the impulse.

Let $a<X_*<b$ be real numbers with $(a,b)\subseteq U$. Suppose that $F(x)<x$ for every $x\in(a,X_*)$ and $x<F(x)$ for every $x\in(X_*,b)$. Then for every $X_0\in(a,b)$ the sequence

$$
|X(k\omega;X_0)-X_*|,\qquad k=0,1,2,\dots,
$$

is nondecreasing.

Since $F$ is continuous, the conditions give $F(X_*)=X_*$, so the solution that starts at $X_*$ has the period $\omega$. If $X_0\ne X_*$, the sequence is strictly increasing, and for every compact subinterval of $(a,b)$ the value $X(k\omega;X_0)$ lies outside it for all large $k$. This is not part of the formal statement.

See [Attraction at the impulse times of a scalar impulsive equation](attraction-at-the-impulse-times-of-a-scalar-impulsive-equation.md) for the opposite signs. See [Repulsion at the impulse times from the ratio of a point to its image under a positive time map](repulsion-at-the-impulse-times-from-the-function-gamma.md) for a condition on the function $\Gamma_\omega$.

## Sources

- Simon Girel and Fabien Crauste, "Existence and stability of periodic solutions of an impulsive differential equation and application to CD8 T-cell differentiation", arXiv:1803.01674 (2018), Section 3 (Lemma 3, Definition 3, Remark 3), <https://doi.org/10.48550/arXiv.1803.01674>. Published version: Journal of Mathematical Biology, Springer Verlag (Germany), 2018, pp.1-32.
