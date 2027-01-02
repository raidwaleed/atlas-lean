# Comparison theorem for projections in a von Neumann algebra

Let $M$ be a [von Neumann algebra](concrete-von-neumann-algebras/a-star-subalgebra-equal-to-its-double-commutant.md) on a complex Hilbert space $H$. A projection of $M$ is an element $p \in M$ with $p = p^* = p^2$, and it is central if it commutes with every element of $M$. For projections $p, q$ of $M$ write $p \sim q$ if some $v \in M$ has $v^* v = p$ and $v v^* = q$, and write $p \precsim q$ if $p \sim q_1$ for some projection $q_1$ of $M$ with $q_1 \le q$.

For all projections $p, q$ of $M$ there is a central projection $z$ of $M$ such that

$$
z q \precsim z p \qquad \text{and} \qquad (1 - z) p \precsim (1 - z) q .
$$

In particular, if $0$ and $1$ are the only central projections of $M$, then $p \precsim q$ or $q \precsim p$.

## Expansion

Write $M'$ for the commutant of $M$, so that $M = M''$. The algebra $M$ is closed in the strong operator topology, because it is a commutant.

*Step 1: two projections $e, f$ of $M$ with $f x e = 0$ for every $x \in M$.* Let $z$ be the projection onto the closed span of the vectors $x e \xi$ with $x \in M$ and $\xi \in H$. This subspace is invariant under $M$ and under $M'$, and both are closed under adjoints, so $z \in M' \cap M'' = M' \cap M$, that is, $z$ is a central projection of $M$. Moreover $e \le z$, because $1 \in M$, and $f z = 0$.

*Step 2: two projections $e, f$ of $M$ with $f x e \ne 0$ for some $x \in M$.* Let $f x e = v |f x e|$ be the polar decomposition. Then $v \in M$: every $y \in M'$ commutes with $f x e$, with $(f x e)^* (f x e)$ and so with its positive square root $|f x e|$, hence $v y$ and $y v$ agree on the range of $|f x e|$; on its orthogonal complement, the kernel of $f x e$, which $y$ maps into itself, both are $0$. So $v \in M'' = M$. The projections $v^* v$ and $v v^*$ project onto the closures of the ranges of $(f x e)^*$ and of $f x e$. So they are nonzero, $v^* v \le e$, $v v^* \le f$ and $v^* v \sim v v^*$.

*Step 3: the theorem.* By Zorn's lemma there is a maximal set of elements $v_i \in M$, $i \in I$, such that the $p_i = v_i^* v_i$ are nonzero pairwise orthogonal projections with $p_i \le p$ and the $q_i = v_i v_i^*$ are pairwise orthogonal projections with $q_i \le q$. The set may be empty. The sums $p_0 = \sum_i p_i$, $q_0 = \sum_i q_i$ and $v = \sum_i v_i$ converge strongly, so they are in $M$, and $v^* v = p_0 \le p$ and $v v^* = q_0 \le q$.

Put $e = p - p_0$ and $f = q - q_0$. If $f x e \ne 0$ for some $x \in M$, step 2 gives a further element to add to the set, against its maximality. So step 1 gives a central projection $z$ with $p - p_0 \le z$ and $(q - q_0) z = 0$. Hence $z q = z q_0$ and $(1 - z) p = (1 - z) p_0$. The element $z v$ gives $z p_0 \sim z q_0$, and $(1 - z) v$ gives $(1 - z) p_0 \sim (1 - z) q_0$. So $z q = z q_0 \sim z p_0 \le z p$ and $(1 - z) p = (1 - z) p_0 \sim (1 - z) q_0 \le (1 - z) q$.

This is the proof, and it is not part of the statement.

- Source-check: look in Takesaki's book for the comparison theorem for projections, compare the statement with it and give the place.

## Depends on

- [A star subalgebra equal to its double commutant](concrete-von-neumann-algebras/a-star-subalgebra-equal-to-its-double-commutant.md)
- [Murray Von Neumann Equivalent](../../../Algebra/not-yet-classified/projection/murray-von-neumann-equivalent.md)

## Proof depends on

- [Polar decomposition of a closed densely defined operator](../../operator-theory/spectral-theory/spectral-measures-and-integrals/polar-decomposition-of-closed-operators.md), here for a bounded operator
- [Closed subspaces as ranges of orthogonal projections](../../hilbert-spaces/hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md)
- [Zorn's lemma](../../../Order/ordered-sets/chains-directed-sets-and-maximality/zorns-lemma.md)

## Sources

- M. Takesaki, *Theory of Operator Algebras I*, Springer, 1979 (not read; unverified).
