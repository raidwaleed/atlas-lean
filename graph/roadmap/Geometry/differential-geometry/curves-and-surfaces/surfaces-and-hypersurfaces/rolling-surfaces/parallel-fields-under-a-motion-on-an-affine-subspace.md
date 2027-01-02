# On a plane, a motion without twist carries parallel fields to constant vectors

Let $M\subset\mathbb R^n$ be a smooth embedded submanifold without boundary of dimension $m$, let $S\subset\mathbb R^n$ be an affine subspace of dimension $m$ (a plane for $m=2$) with space of directions $V$, and let $A:I\to O(n)$ be a [contact motion](contact-motion.md) along smooth paths $x:I\to M$ and $y:I\to S$ that does not twist. Let $u:I\to\mathbb R^n$ be a smooth map with $u(t)\in T_{x(t)}M$ for every $t\in I$.

Then $u$ is a [parallel tangent field](tangent-and-normal-parallel-transport.md) along $x$ if and only if $t\mapsto A(t)u(t)$ is constant. The constant is a vector of $V$. The motion is allowed to slip and to wobble.

## Depends on

- [Contact motion of one embedded submanifold on another](contact-motion.md)
- [Tangent and normal parallel transport along a path in Euclidean space](tangent-and-normal-parallel-transport.md)

## Proof depends on

- [Derivative of a product of functions with values in a normed algebra](../../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md), for the derivative of $A(t)u(t)$ entry by entry
- [Derivative within a set of a finite sum](../../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-within-a-set-of-a-finite-sum.md), for the sums over the entries
- [Derivative of a function into a product of normed spaces](../../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/product-valued-derivatives/derivative-of-a-function-into-a-product.md), for differentiating maps into $\mathbb R^n$ coordinatewise
- [Constancy from a zero right derivative](../../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/constancy-from-a-zero-right-derivative.md), for the constancy of $A(t)u(t)$ when its derivative vanishes

## Expansion

The proof, by differentiating $A(t)u(t)$ and comparing its components in $V$ and in $V^\perp$, is in the pull-request description.

## Sources

- Joel W. Robbin and Dietmar A. Salamon, *Introduction to Differential Geometry*, version of 12 January 2011, §3.3.3, Lemmas 3.29–3.30, pp. 156–157 (not read; unverified), for the definition of a motion without twist.
- The equivalence is derived here.
