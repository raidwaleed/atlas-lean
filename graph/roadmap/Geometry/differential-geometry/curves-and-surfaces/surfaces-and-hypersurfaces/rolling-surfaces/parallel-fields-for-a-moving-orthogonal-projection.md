# Parallel fields for a moving orthogonal projection

Let $I\subseteq\mathbb R$ be an interval of positive length and let $P(t)$ be a
$C^1$ family of orthogonal projections on $\mathbb R^n$. Thus $P(t)^2=P(t)$
and $P(t)$ is symmetric. Fix $s\in I$ and let $u:I\to\mathbb R^n$ be $C^1$
with $P(s)u(s)=u(s)$. Derivatives at included endpoints are one-sided.

Then

$$
\dot u(t)=\dot P(t)u(t)\quad(t\in I)
\quad\Longleftrightarrow\quad
P(t)u(t)=u(t)\ \text{and}\ P(t)\dot u(t)=0\quad(t\in I).
$$

## Depends on

- [Closed subspaces as ranges of orthogonal projections](../../../../../Analysis/hilbert-spaces/hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md), for the projection and its orthogonal range and kernel.
- [A derivative vector within a set](../../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivatives-of-functions-of-one-variable/derivative-vector-within-a-set.md), for derivatives along $I$.

## Proof depends on

- [Positive-definite real or complex inner product](../../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/complex-inner-product-and-its-induced-norm.md), applied to the Euclidean dot product.
- [Derivative of a product of functions with values in a normed algebra](../../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md), for real coordinate products at interior points.
- [Derivative within a set of a finite sum](../../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-within-a-set-of-a-finite-sum.md), for matrix application and the squared length.
- [Mean value theorem for real functions](../../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md), on the segment between $s$ and $t$.

## Expansion

Track the squared length of the component outside the moving range without
assuming in advance that the solution stays in the range.

## Sources

The argument is derived here.
