# A scaling-invariant holomorphic function on an open set meeting every complex line

Let $U\subseteq\mathbb C^n$ be open, with $n\ge1$. Suppose that for every nonzero $z\in\mathbb C^n$ some complex scalar $\lambda$ satisfies $\lambda z\in U$. Let $f:U\to\mathbb C$ be holomorphic, and suppose $f(\lambda z)=f(z)$ whenever $z$ and $\lambda z$ both belong to $U$. Then $f$ is constant on all of $U$. Neither connectedness of $U$ nor invariance of $U$ itself under scaling is assumed.

## Remarks

Openness is in the [usual topology](../../../../Topology/topological-spaces/topological-space.md) of the complex vector space. The complex line through a nonzero vector $z$ is the image of the [linear map](../../../../Algebra/modules/linear-map.md) $\lambda\mapsto\lambda z$. Holomorphy means [complex differentiability](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md) at each point of the open set.

## Proof sketch

If $0\in U$, scaling any point to zero already gives the conclusion. Otherwise, for $z\ne0$ set $F(z)=f(\lambda z)$ using any representative $\lambda z\in U$. Such a $\lambda$ is nonzero. Any two representatives differ by a nonzero scalar, so this definition is independent of the choice. It agrees with $f$ on $U$ and gives the same value on all nonzero multiples of $z$. By openness the same $\lambda$ works throughout a neighborhood of $z$. There $F$ is a composition with a fixed scalar multiplication; by the [chain rule](../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md) its real derivative is a composition of complex-linear maps, so $F$ is holomorphic.

The unit sphere in $\mathbb C^n$ is closed and bounded in finite real dimension and hence compact, by the [Heine–Borel theorem](../../../../Topology/metric-spaces/heine-borel.md).

By the [extreme value theorem](../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md), the continuous function $|F|$ attains its maximum on that sphere at a point $x$. Every nonzero vector scales to a point of the sphere, so this is a maximum over the entire punctured space.

Given $y\ne0$ proportional to $x$, we already know $F(y)=F(x)$. Otherwise the affine complex line $x+t(y-x)$ avoids zero for every $t\in\mathbb C$. The holomorphic restriction $t\mapsto F(x+t(y-x))$ attains its maximum modulus at $t=0$, so [it is constant](../../cauchy-theory/maximum-modulus-principle.md). Taking $t=1$ gives $F(y)=F(x)$ in this case as well. Restricting back to $U$ proves the assertion.

## Related topics

- [Homogeneous entire functions are homogeneous polynomials](exists-is-homogeneous-eq-eval-of-homogen.md): the polynomial classification applies to functions already entire on the full vector space. Here a representative of every line is enough, even when the origin is missing.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=51), v4.5 (December 9, 2026), §2.1. The holomorphic assertion is posed as an exercise in Exercise 2.1.12(a), printed p. 51. The argument above uses holomorphic composition (Theorem 1.3.5, p. 29) and the maximum principle (Theorem 1.2.8, p. 25). It does not address the meromorphic question in part (b).
