# Derivatives of a mollification from weak derivatives

Let $n\ge0$, let $U\subseteq\mathbb R^n$ be open, let $1\le p\le\infty$ and let $u\in L^p(U)$ be real. Let $\alpha=(\alpha_1,\ldots,\alpha_n)$ be a multi-index of natural numbers, and let $g$ be a [weak derivative](../sobolev-classes-on-space-time-cylinders/is-weak-deriv-on.md) $D^\alpha u$ of $u$ on $U$; so $g$ is locally integrable on $U$. Let $K:\mathbb R^n\to\mathbb R$ be infinitely differentiable with compact support, and let $x\in\mathbb R^n$ be a point such that the closed support of the function $y\mapsto K(x-y)$ is contained in $U$. Then

$$
D^\alpha\Bigl(z\mapsto\int_U u(y)K(z-y)\,dy\Bigr)(x)=\int_U g(y)K(x-y)\,dy .
$$

On the left, $D^\alpha=\partial_1^{\alpha_1}\cdots\partial_n^{\alpha_n}$ is the classical mixed derivative, with the derivatives in the coordinates of highest index applied first; for $\alpha=0$, and so for $n=0$, it is the identity.

See [Local smooth approximation of Sobolev functions by mollification](friedrichs-mollifier-sobolev-approximation.md) for the case of the standard mollifiers $K=\eta_\varepsilon$ and the convergence as $\varepsilon\to0$.

## Remarks

The function $z\mapsto\int_U u(y)K(z-y)\,dy$ is infinitely differentiable on $\mathbb R^n$, because $u$ extended by zero outside $U$ is locally integrable, so the derivative on the left exists and does not depend on the order of the partial derivatives. The kernel $K$ need not be nonnegative, and its integral need not be $1$. The condition on $x$ holds when $K$ vanishes outside the closed ball of radius $\varepsilon$ about the origin and the closed ball of radius $\varepsilon$ about $x$ is contained in $U$. This is not part of the formal statement.

## Proof sketch

The derivatives of the convolution fall on the smooth kernel, so the left side is $\int_U u(y)(D^\alpha K)(x-y)\,dy$. The function $\psi(y)=K(x-y)$ is a test function on $U$ by the condition on $x$, and $(D^\alpha K)(x-y)=(-1)^{|\alpha|}D^\alpha\psi(y)$. The definition of the weak derivative, tested with $\psi$, gives the right side.

## Sources

- [L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010](https://doi.org/10.1090/gsm/019), Section 5.3.1, Theorem 1 (Local approximation by smooth functions), pp. 264–265, for the standard mollifiers.
