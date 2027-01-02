# Decomposition of a von Neumann algebra into types I, II$_1$, II$_\infty$ and III

Let $M$ be a [von Neumann algebra](concrete-von-neumann-algebras/a-star-subalgebra-equal-to-its-double-commutant.md) on a complex Hilbert space. A projection of $M$ is an element $e \in M$ with $e = e^* = e^2$, and it is central if it commutes with every element of $M$. A projection $e$ of $M$ is

- abelian if the algebra $e M e$ is commutative;
- finite if every $v \in M$ with $v^* v = e$ and $v v^* \le e$ has $v v^* = e$.

A central projection $z$ of $M$ is

- of type I if every nonzero central projection $w \le z$ of $M$ has a nonzero abelian projection $e \le w$;
- of type II$_1$ if $z$ is finite and there is no nonzero abelian projection $e \le z$;
- of type II$_\infty$ if there is no nonzero abelian projection $e \le z$, there is no nonzero finite central projection $w \le z$, and every nonzero central projection $w \le z$ of $M$ has a nonzero finite projection $e \le w$;
- of type III if there is no nonzero finite projection $e \le z$.

The projections $e$ are meant to be projections of $M$. The projection $0$ is of each of the four types.

Then there is exactly one quadruple of pairwise orthogonal central projections $z_{\mathrm I}$, $z_{\mathrm{II}_1}$, $z_{\mathrm{II}_\infty}$, $z_{\mathrm{III}}$ of $M$, of types I, II$_1$, II$_\infty$ and III in this order, such that

$$
z_{\mathrm I} + z_{\mathrm{II}_1} + z_{\mathrm{II}_\infty} + z_{\mathrm{III}} = 1 .
$$

So $M$ is the direct sum of the four algebras $M z_{\mathrm I}$, $M z_{\mathrm{II}_1}$, $M z_{\mathrm{II}_\infty}$ and $M z_{\mathrm{III}}$, some of which may be $0$.

## Expansion

*Four facts.*

1. An abelian projection $e$ is finite. If $v^* v = e$ and $v v^* \le e$, then $v = e v e \in e M e$, and this algebra is commutative, so $v v^* = v^* v = e$.
2. A projection $f \le e$ of a finite projection $e$ is finite, and a projection $f \le e$ of an abelian projection $e$ is abelian. The second part holds because $f M f \subseteq e M e$. For the first, let $v^* v = f$ and $v v^* \le f$, and put $u = v + (e - f)$. Then $u^* u = e$ and $u u^* = v v^* + (e - f) \le e$, so $u u^* = e$ and $v v^* = f$.
3. Let $S$ be a set of central projections and let $s$ be its supremum, the projection onto the closed span of their ranges. This subspace is invariant under $M$ and under its commutant, so $s$ is a central projection of $M$. If $e$ is a projection with $w e = 0$ for every $w \in S$, then $s e = 0$. So if $e \le s$ is nonzero, then $w e \ne 0$ for some $w \in S$. If moreover $e$ is abelian or finite, then by fact 2 so is the projection $w e \le w$. So if no $w \in S$ has a nonzero abelian (or finite) projection below it, neither has $s$.
4. If the members of $S$ in fact 3 are finite, then $s$ is finite. Let $v^* v = s$ and $f = v v^* \le s$. For $w \in S$ we have $(w v)^* (w v) = w s = w$ and $(w v)(w v)^* = w f \le w$, so $w f = w$, that is, $w \le f$. Hence $s \le f$, and $f = s$.

*Existence.* Let $a$ be the supremum of the central projections that have no nonzero abelian projection below them, and $b$ the supremum of those that have no nonzero finite projection below them. By fact 3 the projection $a$ has no nonzero abelian projection below it and $b$ has no nonzero finite one, and by fact 1 we have $b \le a$. Let $t$ be the supremum of the finite central projections $w \le a - b$, which is finite by fact 4. Put

$$
z_{\mathrm I} = 1 - a , \qquad z_{\mathrm{II}_1} = t , \qquad z_{\mathrm{II}_\infty} = a - b - t , \qquad z_{\mathrm{III}} = b .
$$

These are pairwise orthogonal central projections with sum $1$. A nonzero central projection $w \le 1 - a$ is not below $a$, so it has a nonzero abelian projection below it: $z_{\mathrm I}$ is of type I. The projection $t$ is finite and $t \le a$, so it is of type II$_1$. Let $w \le a - b - t$ be a nonzero central projection. It is not finite, since otherwise $w \le t$; it has no nonzero abelian projection below it, because $w \le a$; and it has a nonzero finite one, because it is not below $b$. So $a - b - t$ is of type II$_\infty$. By the choice of $b$, the projection $b$ is of type III.

*Uniqueness.* Let $z$ and $z'$ be central projections of two different types among the four. Then $z z' = 0$. Otherwise $w = z z'$ is a nonzero central projection below both. Below one of type I, $w$ has a nonzero abelian projection below it, which is finite by fact 1; this excludes the other three types. Below one of type II$_1$, $w$ is finite by fact 2, which excludes types II$_\infty$ and III. Below one of type II$_\infty$, $w$ has a nonzero finite projection below it, which excludes type III. So for a second quadruple $z'_{\mathrm I}, \dots, z'_{\mathrm{III}}$ of the same kind, the product of a member of the first quadruple and a member of the second one for a different type is $0$. Multiply $1 = z'_{\mathrm I} + z'_{\mathrm{II}_1} + z'_{\mathrm{II}_\infty} + z'_{\mathrm{III}}$ by $z_{\mathrm I}$: this gives $z_{\mathrm I} = z_{\mathrm I} z'_{\mathrm I}$, so $z_{\mathrm I} \le z'_{\mathrm I}$, and $z'_{\mathrm I} \le z_{\mathrm I}$ by symmetry. The other three types are treated in the same way.

This is the proof, and it is not part of the statement.

- Source-check: look in Takesaki's book for the definitions of the types and for the decomposition of a von Neumann algebra into types, compare the statement with them and give the place.

## Depends on

- [A star subalgebra equal to its double commutant](concrete-von-neumann-algebras/a-star-subalgebra-equal-to-its-double-commutant.md)

## Proof depends on

- [Closed subspaces as ranges of orthogonal projections](../../hilbert-spaces/hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md)

## Sources

- M. Takesaki, *Theory of Operator Algebras I*, Springer, 1979 (not read; unverified).
