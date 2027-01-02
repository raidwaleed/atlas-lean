# Extending norm bounds from a spherical net

Let $k$ be a natural number. Write $|\cdot|$ for the Euclidean norm on $\mathbb R^k$ and let $p$ be any seminorm on $\mathbb R^k$, for instance a norm. Let $0<\delta<1$ and let $M$ and $\gamma$ be real numbers. Suppose $N$ is a finite subset of $\mathbb R^k$ such that each Euclidean unit vector has Euclidean distance at most $\delta$ from some point of $N$. If

$$
M(1-\gamma)\le p(\psi)\le M(1+\gamma)\qquad(\psi\in N),
$$

then every Euclidean unit vector $\theta$ satisfies

$$
\frac{M(1-\gamma-2\delta)}{1-\delta}\le p(\theta)\le\frac{M(1+\gamma)}{1-\delta}.
$$

## Proof sketch

For $k=0$ there are no unit vectors and nothing is to be shown. Let $k\ge1$. The Euclidean unit sphere is nonempty and compact and $p$ is continuous, so $p$ has a greatest value on it. Homogeneity and the triangle inequality, applied to a point where it is attained and a point of $N$ near it, give the upper bound; the lower bound follows by comparing $\theta$ with a point of $N$ near it.

## Sources

- Keith Ball, [*An Elementary Introduction to Modern Convex Geometry*](https://library.slmath.org/books/Book31/files/ball.pdf), in *Flavors of Geometry*, MSRI Publications 31 (1997), Lecture 9, Lemma 9.2 and proof, p. 49.
- Mathlib, [`LinearMap.continuous_of_finiteDimensional`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Module/FiniteDimension.lean#L287-L289) gives, for a norm, continuity of the identity from Euclidean space to the space with that norm.
