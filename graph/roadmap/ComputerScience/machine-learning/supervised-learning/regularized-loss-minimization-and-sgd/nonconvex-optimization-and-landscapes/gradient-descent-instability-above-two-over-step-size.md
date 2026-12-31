# Gradient descent with a positive step size is unstable at a critical point where the gradient is differentiable and the Hessian has an eigenvalue above twice the reciprocal step size

Let $f : \mathbb{R}^d \to \mathbb{R}$, $d \ge 1$, be differentiable, let $x^*$ be a point with $\nabla f(x^*) = 0$ at which $\nabla f$ is differentiable, and let $H$ be the Hessian of $f$ at $x^*$, a symmetric matrix. Let $\eta > 0$ be a step size, and suppose that $H$ has an eigenvalue $\lambda > 2/\eta$.

Then the fixed point $x^*$ of the gradient descent map $g(x) = x - \eta \nabla f(x)$ is linearly unstable: the derivative $I - \eta H$ of $g$ at $x^*$ has the eigenvalue $1 - \eta \lambda < -1$, so its spectral radius is greater than $1$. The fixed point is also unstable for the map $g$ itself: there is a radius $\rho > 0$ such that for every $\delta > 0$ there are a starting point $x_0$ with $\|x_0 - x^*\| < \delta$ and an integer $t \ge 1$ for which the iterate $x_t$, defined by $x_{s+1} = g(x_s)$ for $s \ge 0$, satisfies $\|x_t - x^*\| > \rho$.

## Remarks

The point $x^*$ may be a local or a global minimum of $f$. At a [strict saddle point](strict-saddle-property.md) the Hessian has a negative eigenvalue, which is a different condition; a critical point can satisfy both.

## Expansion

The derivative of $g$ at $x^*$ is the symmetric matrix $I - \eta H$, which has the eigenvalue $1 - \eta \lambda < -1$. Split $\mathbb{R}^d$ into the sum $E$ of the eigenspaces of $I - \eta H$ for eigenvalues of absolute value greater than $1$ and the orthogonal complement $F$ of $E$. In a small ball around $x^*$ the map $g$ differs from its linear part by at most a small multiple of the distance to $x^*$. So it maps the points of the ball whose displacement from $x^*$ has an $E$-component at least as long as its $F$-component to points with the same property, and it multiplies the length of the $E$-component by at least a fixed factor greater than $1$. An orbit that starts at such a point other than $x^*$ must therefore leave the ball. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Wu, Ma and E for the stability condition of gradient descent at a minimum, compare the statement with it and give the place.

## Depends on

None.

## Proof depends on

None.

## Sources

- L. Wu, C. Ma and W. E, "How SGD selects the global minima in over-parameterized learning: a dynamical stability perspective", *Advances in Neural Information Processing Systems* 31 (NeurIPS 2018), 2018 (not read; unverified).
