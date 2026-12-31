# Ganesan's bound for the order of a ring with a finite positive number of nonzero right zero divisors

Let $R$ be an associative ring, not necessarily commutative and not necessarily with an identity element. An element $x \in R$ is called a right zero divisor here if there is $y \in R$ with $y \ne 0$ and $yx = 0$. Suppose that the number $n$ of the right zero divisors $x \ne 0$ of $R$ is finite and that $n \ge 1$. Then $R$ is finite, and

$$
|R| \le (n + 1)^2 .
$$

## Expansion

Choose $a \ne 0$ and $z \ne 0$ in $R$ with $za = 0$. The map $x \mapsto ax$ is an endomorphism of the additive group of $R$. Each nonzero element of its kernel is a right zero divisor, because $a \ne 0$, and each nonzero element $ax$ of its image is a right zero divisor, because $z(ax) = 0$. So the kernel and the image have at most $n + 1$ elements each, and $|R|$ is the product of their orders. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Ganesan's article for the bound on the order of a ring with finitely many zero divisors, compare the statement, the convention on one-sided zero divisors and the role of an identity element with it and give the place.

## Depends on

- [Ring, not necessarily with an identity element](../../../../rings-and-fields/ring.md)

## Proof depends on

- [Lagrange's theorem: the order of a group is the number of cosets of a subgroup times its order](../../../../../GroupTheory/group-basics/lagrange-theorem.md)
- [First isomorphism theorem for groups](../../../../../GroupTheory/group-basics/first-isomorphism-groups.md)

## Related topics

- [Nonzero zero divisors](../../../../../RingTheory/ideals-and-constructions/zero-divisor-graph/vertex.md), for commutative rings

## Sources

- N. Ganesan, "Properties of rings with a finite number of zero-divisors", *Mathematische Annalen* 157 (1964), 215–218 (not read; unverified).
