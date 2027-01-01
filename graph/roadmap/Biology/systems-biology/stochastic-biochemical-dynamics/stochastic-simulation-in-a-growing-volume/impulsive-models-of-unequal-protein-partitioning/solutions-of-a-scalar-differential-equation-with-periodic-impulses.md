# Solutions of a scalar differential equation with periodic impulses

Let $g:\mathbb R\to\mathbb R$ and $U\subseteq\mathbb R$, and let $\omega$, $\alpha$ and $X_0$ be real numbers. A function $X:\mathbb R\to\mathbb R$ is called a *solution of the impulsive equation* on $[0,\infty)$ with values in $U$ when it satisfies the following conditions.

- $X(0)=X_0$, and $X(t)\in U$ for every $t\ge0$.
- At every $t>0$ that is not of the form $k\omega$ with an integer $k\ge1$, $X$ is differentiable and $X'(t)=g(X(t))$.
- $X$ is right-continuous at $k\omega$ for every integer $k\ge0$.
- For every integer $k\ge1$ the left limit $X(k\omega^-)$ of $X$ at $k\omega$ exists, and $X(k\omega)=(1+\alpha)\,X(k\omega^-)$.

For $\omega>0$ these conditions describe the equation

$$
X'(t)=g(X(t))\quad(t>0,\ t\ne k\omega),\qquad X(k\omega^+)=(1+\alpha)\,X(k\omega^-)\quad(k\ge1),\qquad X(0)=X_0,
$$

where the value at an impulse time is the right limit, that is, the value after the impulse.

See [Periodic solutions of a scalar impulsive differential equation](periodic-solutions-of-a-scalar-impulsive-differential-equation.md) for the solution in terms of the flow of $x'=g(x)$ and for a criterion of periodicity. See [Uniqueness of solutions of a scalar impulsive equation with a Lipschitz vector field](uniqueness-of-solutions-of-a-scalar-impulsive-equation.md) for the uniqueness, and [Existence of solutions of a scalar impulsive equation with a global flow](existence-of-solutions-of-a-scalar-impulsive-equation.md) for the existence.

## Remarks

The source's claims beyond the statement above. The source asks for absolute continuity between the impulse times in its definition of a solution (Definition 1).

## Sources

- Simon Girel and Fabien Crauste, "Existence and stability of periodic solutions of an impulsive differential equation and application to CD8 T-cell differentiation", arXiv:1803.01674 (2018), Section 2 (Definition 1, Proposition 1), <https://doi.org/10.48550/arXiv.1803.01674>. Published version: Journal of Mathematical Biology, Springer Verlag (Germany), 2018, pp.1-32.
