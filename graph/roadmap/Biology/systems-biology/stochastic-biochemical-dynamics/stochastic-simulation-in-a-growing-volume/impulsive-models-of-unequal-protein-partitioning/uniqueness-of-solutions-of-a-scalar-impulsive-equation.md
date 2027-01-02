# Uniqueness of solutions of a scalar impulsive equation with a Lipschitz vector field

Let $g:\mathbb R\to\mathbb R$ be Lipschitz continuous on $U$, where either $U=\mathbb R$, or $g(0)=0$ and $U$ is $[0,\infty)$ or $(-\infty,0]$. Let $\varphi$ be the [flow](flow-of-a-scalar-autonomous-equation-on-an-admissible-domain.md) of $x'=g(x)$ on $U$: for $x\in U$, $\varphi_0(x)=x$, and for every real $t$ the value $\varphi_t(x)$ lies in $U$ and $\frac{d}{dt}\varphi_t(x)=g(\varphi_t(x))$. Let $\omega>0$ and $\alpha>-1$, and put $F(x)=(1+\alpha)\,\varphi_\omega(x)$, which maps $U$ into itself; $F^k$ is its $k$-th iterate. For $x_0\in U$ let

$$
X(t;x_0)=\varphi_{t-k\omega}\big(F^k(x_0)\big)\qquad\text{for } k\omega\le t<(k+1)\omega,\quad k=0,1,2,\dots
$$

This is the solution of the impulsive equation that starts at $x_0$; see [Existence of solutions of a scalar impulsive equation with a global flow](existence-of-solutions-of-a-scalar-impulsive-equation.md).

Let $X_0\in U$, and let $Y$ be a [solution of the impulsive equation](solutions-of-a-scalar-differential-equation-with-periodic-impulses.md) on $[0,\infty)$ with values in $U$ and $Y(0)=X_0$. Then $Y(t)=X(t;X_0)$ for every $t\ge0$. So any two solutions with the same initial value agree on $[0,\infty)$.

Uniqueness also holds if the second condition in the definition of a solution is weakened: $Y$ need only be absolutely continuous on every compact subinterval of $(k\omega,(k+1)\omega)$, $k\ge0$, with $Y'(t)=g(Y(t))$ for almost every $t$ there, and the other conditions stay. Since $g$ is continuous on $U$, $Y$ is then continuously differentiable on these intervals and satisfies the equation everywhere there. This is not part of the formal statement.

## Proof sketch

Suppose that $Y(k\omega)=F^k(X_0)$. On $(k\omega,(k+1)\omega)$ the function $Y$ solves $x'=g(x)$, and it is right-continuous at $k\omega$, so by uniqueness for Lipschitz equations $Y(t)=\varphi_{t-k\omega}(F^k(X_0))$ for $k\omega\le t<(k+1)\omega$. Its left limit at $(k+1)\omega$ is $\varphi_\omega(F^k(X_0))$, so $Y((k+1)\omega)=(1+\alpha)\,\varphi_\omega(F^k(X_0))=F^{k+1}(X_0)$. The claim follows by induction on $k$.

## Sources

- Simon Girel and Fabien Crauste, "Existence and stability of periodic solutions of an impulsive differential equation and application to CD8 T-cell differentiation", arXiv:1803.01674 (2018), Section 2 (Proposition 1), <https://doi.org/10.48550/arXiv.1803.01674>. Published version: Journal of Mathematical Biology, Springer Verlag (Germany), 2018, pp.1-32.
