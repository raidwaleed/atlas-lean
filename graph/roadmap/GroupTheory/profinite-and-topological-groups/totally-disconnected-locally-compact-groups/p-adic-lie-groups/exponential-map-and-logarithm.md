# Exponential map and logarithm of a Lie group over the p-adic numbers

Let $p$ be a prime and $d \ge 0$ an integer. Let $G$ be a [Lie group](../../../../Geometry/differential-geometry/differentiable-manifolds/lie-theory/lie-groups/lie-group/lie-group.md) of dimension $d$ over $\mathbb{Q}_p$: a group that is also an analytic manifold modelled on $\mathbb{Q}_p^d$ and whose multiplication and inversion are analytic. Let $\mathfrak{g} = T_1 G$ be its tangent space at the identity, a $\mathbb{Q}_p$-vector space of dimension $d$.

Then there are a [full lattice](full-p-adic-lattice.md) $\Lambda \subseteq \mathfrak{g}$, an open subgroup $V$ of $G$ and an analytic bijection $\exp : \Lambda \to V$ with an analytic inverse, such that

1. $\exp(0) = 1$, and the derivative of $\exp$ at $0$ is the identity map of $\mathfrak{g}$;
2. $\exp((s + t) X) = \exp(s X) \exp(t X)$ for all $X \in \Lambda$ and all $s, t \in \mathbb{Z}_p$.

The inverse map $\log : V \to \Lambda$ is the logarithm of $G$ on $V$. In particular $\log(v^n) = n \log v$ for all $v \in V$ and $n \in \mathbb{Z}$.

Moreover, the map is unique near $0$: if $\Lambda'$, $V'$ and $\exp' : \Lambda' \to V'$ have the same properties, then $\exp$ and $\exp'$ agree on $p^k \Lambda$ for some integer $k \ge 0$ with $p^k \Lambda \subseteq \Lambda'$.

## Expansion

In a suitable analytic chart at the identity the multiplication of $G$ is given by power series $F(x, y)$ with coefficients in $\mathbb{Z}_p$, on small arguments. For a tangent vector $X$, solve the differential equation $y'(t) = A(y(t)) X$ with $y(0) = 0$ by a formal power series, where $A(y)$ is the matrix of the partial derivatives of $F(y, u)$ in $u$ at $u = 0$. The coefficient of $t^n$ in the solution is $P_n(X)/n!$, where the entries of $P_n$ are homogeneous polynomials of degree $n$ with coefficients in $\mathbb{Z}_p$. As $n!$ is divisible by $p$ at most $n - 1$ times for $n \ge 1$, the series $\sum_{n \ge 1} P_n(X)/n!$ converges for $X \in p^2 \mathbb{Z}_p^d$, and it defines there a bijection of $p^2 \mathbb{Z}_p^d$ onto itself. Uniqueness for the formal differential equation gives the second property. For the uniqueness of the exponential map near $0$ one shows that $t \mapsto \log(\exp'(tX))$ is continuous and additive on $\mathbb{Z}_p$, hence linear, and compares derivatives at $0$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Serre's lecture notes and in the third chapter of Bourbaki's book for the exponential map of a Lie group over a field complete for an ultrametric absolute value, compare the statement with them and give the places.

## Depends on

- [Lie group](../../../../Geometry/differential-geometry/differentiable-manifolds/lie-theory/lie-groups/lie-group/lie-group.md)
- [The Lie algebra as the tangent space at the identity](../../../../Geometry/differential-geometry/differentiable-manifolds/lie-theory/lie-algebra-of-a-lie-group/tangent-space-at-the-identity.md)
- [Full lattice in a p-adic vector space](full-p-adic-lattice.md)
- [The field of p-adic numbers](../../../../NumberTheory/p-adic-numbers/p-adic-valuations-norms-and-completion/p-adic-numbers.md)
- [The ring of p-adic integers](../../../../NumberTheory/p-adic-numbers/p-adic-integers-perfections-and-tilts/p-adic-integers.md)
- [A convergent local multilinear expansion](../../../../Analysis/calculus-in-normed-spaces/analytic-maps/analytic-maps-on-normed-spaces/a-convergent-local-multilinear-expansion.md), for analytic maps

## Proof depends on

- [A Lie group is a topological group](../../../../Geometry/differential-geometry/differentiable-manifolds/lie-theory/lie-groups/lie-group/a-lie-group-is-a-topological-group.md)
- [Substitution preserves local analyticity](../../../../Analysis/calculus-in-normed-spaces/analytic-maps/composition-of-analytic-maps/substitution-preserves-local-analyticity.md)

## Sources

- J.-P. Serre, *Lie Algebras and Lie Groups*, 2nd ed., Lecture Notes in Mathematics 1500, Springer, 1992 (not read; unverified).
- N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 1–3*, Springer, 1989 (not read; unverified).
