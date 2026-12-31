# Le Chatelier principle for smooth factor demands

Let $n, m \ge 1$ be integers. A firm uses $n$ variable factors in quantities $x \in (0, \infty)^n$ and $m$ factors that are fixed in the short run, in quantities $z \in (0, \infty)^m$. Its production function $f : (0, \infty)^n \times (0, \infty)^m \to \mathbb{R}$ is twice continuously differentiable, and its Hessian matrix is negative definite at every point. The output price is a constant $p > 0$. At factor prices $w \in \mathbb{R}^n$ and $r \in \mathbb{R}^m$ the profit is

$$\Pi(x, z; w, r) = p f(x, z) - w \cdot x - r \cdot z.$$

Suppose that $(x_0, z_0)$ maximises $\Pi(\cdot, \cdot\,; w_0, r_0)$ over $(0, \infty)^n \times (0, \infty)^m$ for some prices $w_0$ and $r_0$. Then for all $w$ in a neighbourhood of $w_0$ there are

- exactly one maximiser $(x^L(w), z^L(w))$ of $\Pi(\cdot, \cdot\,; w, r_0)$ over $(0, \infty)^n \times (0, \infty)^m$, the long-run factor demand, and
- exactly one maximiser $x^S(w)$ of $\Pi(\cdot, z_0; w, r_0)$ over $(0, \infty)^n$, the short-run demand for the variable factors when the fixed factors stay at $z_0$.

The maps $x^L$ and $x^S$ are continuously differentiable near $w_0$ and $x^L(w_0) = x^S(w_0) = x_0$. The matrices $Dx^L(w_0)$ and $Dx^S(w_0)$ of their partial derivatives in $w$ are symmetric and negative definite, and

$$Dx^S(w_0) - Dx^L(w_0)$$

is positive semidefinite. In particular, for every variable factor $i$,

$$\frac{\partial x^L_i}{\partial w_i}(w_0) \le \frac{\partial x^S_i}{\partial w_i}(w_0) < 0.$$

## Expansion

Since $\Pi$ is strictly concave in the quantities, a point is its only maximiser as soon as its first derivatives vanish there. The implicit function theorem, applied to these first-order conditions, gives the two demands near $w_0$ and their derivatives. Write the Hessian matrix of $-f$ at $(x_0, z_0)$ in blocks $A$, $B$, $B^{\mathsf T}$, $D$, where $A$ belongs to the variable factors and $D$ to the fixed ones. Then $Dx^S(w_0) = -(pA)^{-1}$, and $Dx^L(w_0) = -\bigl(p(A - B D^{-1} B^{\mathsf T})\bigr)^{-1}$, because, by block elimination, the upper left block of the inverse of a block matrix is the inverse of a Schur complement. The Schur complement is at most $A$ in the Löwner order, and inversion reverses this order on positive definite matrices, as a congruence shows that turns one of the two matrices into the identity. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Samuelson's book for the comparison of factor demands with and without additional fixed factors, compare the statement with it and give the place.

## Depends on

- [Hessian matrix](../../Analysis/real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/hessian-matrix/hessian-matrix.md)
- [Positive definite matrix](../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/pos-def.md)

## Proof depends on

- [Implicit function theorem](../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md)
- [Interior first-order conditions for profit maximization and cost minimization](profit-function/interior-first-order-conditions.md)
- [Schur complement of the lower-right block](../../LinearAlgebra/positive-definite-matrices/positive-definiteness-of-schur-complements/schur-complement.md)
- [Schur complement of a positive-definite block matrix is positive definite](../../LinearAlgebra/positive-definite-matrices/positive-definiteness-of-schur-complements/schur-complement-pos-def.md)
- [The inverse of a positive definite matrix is positive definite](../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/pos-def-inv.md)
- [Comparing matrices by a positive semidefinite difference](../../LinearAlgebra/positive-definite-matrices/the-l-wner-order-on-matrices/comparing-matrices-by-a-positive-semidefinite-di.md)

## Sources

- P. A. Samuelson, *Foundations of Economic Analysis*, Harvard University Press, 1947 (not read; unverified).
