# Levi's characterisation of free monoids

Let $M$ be a monoid with identity $1$. It is *free on* a subset $X \subseteq M$ if every element of $M$ is the product $x_1 \cdots x_n$ of exactly one finite sequence $(x_1, \dots, x_n)$ of elements of $X$, where $n \ge 0$ and the empty product is $1$. It is *free* if it is free on some subset. An *atom* of $M$ is an element $a \ne 1$ such that $a = bc$ with $b, c \in M$ implies $b = 1$ or $c = 1$.

The monoid $M$ is free if and only if both of the following conditions hold.

1. (Equidivisibility.) For all $a, b, c, d \in M$ with $ab = cd$ there is $u \in M$ such that $a = cu$ and $d = ub$, or $c = au$ and $b = ud$.
2. (Length.) There is a map $\lambda \colon M \to \{0, 1, 2, \dots\}$ such that $\lambda(ab) = \lambda(a) + \lambda(b)$ for all $a, b \in M$, and $\lambda(a) = 0$ only for $a = 1$.

Moreover, if $M$ is free, then the set of atoms of $M$ is the only subset on which $M$ is free, and the map $\lambda$ in condition 2 can be chosen with $\lambda(a) = 1$ for every atom $a$.

## Expansion

In a free monoid, the length of a word is a map as in condition 2, and condition 1 is Levi's lemma for words. For the converse, induction on $\lambda$ writes every element as a product of atoms. If $a_1 \cdots a_m = b_1 \cdots b_n$ with atoms $a_i$ and $b_j$, then condition 1, applied to the first factors, gives $u$ with $a_1 = b_1 u$ or $b_1 = a_1 u$. As both are atoms, $u = 1$, so $a_1 = b_1$, and the second equation of condition 1 gives $a_2 \cdots a_m = b_2 \cdots b_n$. Induction completes the proof that the factorisation is unique. If $M$ is free on some subset, this subset is the set of atoms: its elements are atoms, and a product of two or more of them is a product of two elements different from $1$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Levi's article for the characterisation of free semigroups or monoids, compare the statement with it, in particular the condition on the length, and give the place.

## Depends on

- [Free monoid of finite words](free-monoid-of-finite-words.md)

## Proof depends on

- [Length-directed Levi's lemma](../../../TheoryOfComputation/decision-procedures/string-constraints-and-word-equations/levi-of-le.md)

## Sources

- F. W. Levi, "On semigroups", *Bulletin of the Calcutta Mathematical Society* 36 (1944), 141–146 (not read; unverified).
- M. Lothaire, *Combinatorics on Words*, Addison-Wesley, 1983 (not read; unverified).
