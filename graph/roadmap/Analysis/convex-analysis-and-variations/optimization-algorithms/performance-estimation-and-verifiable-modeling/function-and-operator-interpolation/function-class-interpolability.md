# Exact interpolability by a function class

A finite set of sampled triples $\{(x_i, g_i, f_i)\}_{i \in I}$ in $H \times H \times \mathbb{R}$ is $\mathcal{F}$-interpolable for a function class $\mathcal{F}$ on a real Hilbert space $H$ if some $f \in \mathcal{F}$ simultaneously matches every function value $f(x_i) = f_i$ and every gradient or subgradient $g_i$.

Let $H$ be a real Hilbert space, let $I$ be a finite index set, and let $\mathcal{F}$ be a class of functions of one of two kinds: proper convex functions $f \colon H \to \mathbb{R} \cup \{+\infty\}$, or Fréchet differentiable functions $f \colon H \to \mathbb{R}$. A finite collection of triples $S = \{(x_i, g_i, f_i)\}_{i \in I} \subset H \times H \times \mathbb{R}$ is called **$\mathcal{F}$-interpolable** if there is a function $f \in \mathcal{F}$ such that, for every $i \in I$,

$$
f(x_i) = f_i \qquad \text{and} \qquad \begin{cases} g_i \in \partial f(x_i) & \text{for a class of convex functions},\\ g_i = \nabla f(x_i) & \text{for a class of differentiable functions}. \end{cases}
$$

Here $\partial f(x_i)$ is the convex subdifferential. For a convex function that is Fréchet differentiable at $x_i$ it is $\{\nabla f(x_i)\}$, so the two conditions agree for a class of both kinds. A class of the second kind is the smooth nonconvex class $\mathcal{F}_{-L, L}(H)$ with $0 < L < \infty$, which consists of the Fréchet differentiable functions $f \colon H \to \mathbb{R}$ with $L$-Lipschitz gradient. More generally, for a class of proper extended-real functions with a specified subdifferential, interpolation asks for one member $f$ with $f(x_i)=f_i$ and $g_i$ in $\partial f(x_i)$ for every $i$.

A finite system of algebraic inequalities on the data $\{(x_i, g_i, f_i)\}_{i \in I}$ is a **necessary and sufficient interpolation condition** for $\mathcal{F}$ when $S$ satisfies the inequalities if and only if $S$ is $\mathcal{F}$-interpolable. A black-box first-order method with finitely many steps uses a function only through finitely many such triples, and an interpolation condition of this kind says exactly which finite collections of triples come from functions in $\mathcal{F}$.

## Depends on

- [The class of smooth strongly convex functions](smooth-strongly-convex-function-class.md)
- [Subdifferential of a convex function](../../../optimality-conditions-duality-and-subdifferentials/subdifferential-calculus/convex-subdifferential.md)

## Proof depends on

- [The class of smooth strongly convex functions](smooth-strongly-convex-function-class.md)
- [Subdifferential of a convex function](../../../optimality-conditions-duality-and-subdifferentials/subdifferential-calculus/convex-subdifferential.md)

## Sources

- A. B. Taylor, J. M. Hendrickx, and F. Glineur, "Smooth strongly convex interpolation and exact worst-case performance of first-order methods," *Mathematical Programming* 161(1–2):307–345, 2017, Definition 2, [doi:10.1007/s10107-016-1009-3](https://doi.org/10.1007/s10107-016-1009-3).
- A. B. Taylor, J. M. Hendrickx, and F. Glineur, "Exact worst-case performance of first-order methods for composite convex optimization," *SIAM Journal on Optimization* 27(3):1283–1313, 2017, Section 2, [doi:10.1137/16M108104X](https://doi.org/10.1137/16M108104X).
