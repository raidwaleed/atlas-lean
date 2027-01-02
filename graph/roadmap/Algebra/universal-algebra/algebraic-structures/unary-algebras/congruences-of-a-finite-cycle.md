# Congruences of a finite cycle

Let $n \ge 1$ be an integer, and let $C_n$ be the algebra with the underlying set $\mathbb Z / n \mathbb Z$ and the one unary operation $x \mapsto x + 1$. For a positive divisor $d$ of $n$ let $\theta_d$ be the relation on $\mathbb Z / n \mathbb Z$ in which $x$ and $y$ are related if $x - y$ is the class of a multiple of $d$.

1. The map $d \mapsto \theta_d$ is a bijection from the set of positive divisors of $n$ onto the set of congruences of $C_n$. For positive divisors $d$ and $e$ of $n$, one has $\theta_d \subseteq \theta_e$ if and only if $e$ divides $d$.
2. The algebra $C_n$ is subdirectly irreducible if and only if $n = p^k$ for a prime number $p$ and an integer $k \ge 1$. Here an algebra is called subdirectly irreducible if, among its congruences other than the identity relation, there is a least one; so $C_1$ is not subdirectly irreducible.

## Expansion

A congruence $\theta$ of $C_n$ is preserved by all translations of $\mathbb Z / n \mathbb Z$, because they are iterates of the operation. So $(x, y) \in \theta$ depends only on $y - x$, and the elements related to $0$ form a subgroup, which consists of the classes of the multiples of a divisor $d$ of $n$. This gives item 1. The identity relation is $\theta_n$. So $C_n$ is subdirectly irreducible if and only if there is a divisor of $n$ other than $n$ that is divisible by all divisors of $n$ other than $n$. For $n = p^k$ with $k \ge 1$ this is $p^{k-1}$. If two different primes $p$ and $q$ divide $n$, then a common multiple of $n/p$ and $n/q$ is a multiple of $n$, so there is no such divisor, and for $n = 1$ there is no divisor other than $n$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Jakubíková-Studenovská and Pócs for the congruences of a cycle and for the subdirectly irreducible monounary algebras, compare the statement with it and give the place.

## Depends on

- [Algebras of a finite type](../../../algebraic-identities/undecidable-properties-of-finite-algebras/algebras-of-a-finite-type.md)
- [Congruences of an algebra](../../../algebraic-identities/undecidable-properties-of-finite-algebras/congruences-of-an-algebra.md)
- [Subdirectly irreducible algebras](../../../algebraic-identities/undecidable-properties-of-finite-algebras/subdirectly-irreducible-algebras.md)

## Proof depends on

- [Every subgroup of a cyclic group is cyclic](../../../../GroupTheory/group-basics/cyclic-groups/every-subgroup-of-a-cyclic-group-is-cyclic.md)
- [Finite subgroups of a cyclic group are determined by their orders](../../../../GroupTheory/group-basics/cyclic-groups/finite-subgroups-of-cyclic-group-determined-by-order.md)

## Related topics

- [Homomorphisms between finite cycles](homomorphisms-between-finite-cycles.md)

## Sources

- D. Jakubíková-Studenovská and J. Pócs, *Monounary Algebras*, P. J. Šafárik University, Košice, 2009 (not read; unverified).
