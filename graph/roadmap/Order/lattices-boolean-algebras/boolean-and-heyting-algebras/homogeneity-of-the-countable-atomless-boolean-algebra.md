# Homogeneity of the countable atomless Boolean algebra

Let $B$ be a [Boolean algebra](boolean-algebra.md) with $0 \ne 1$ whose underlying set is countable and that is atomless: for every $b \in B$ with $b \ne 0$ there is a $c \in B$ with $0 < c < b$.

Let $A$ and $A'$ be finite [Boolean subalgebras](boolean-subalgebras/boolean-subalgebras.md) of $B$; they contain the elements $0$ and $1$ of $B$. Let $f \colon A \to A'$ be an [isomorphism of Boolean algebras](../boolean-algebra-isomorphism.md). Then there is an automorphism $g$ of $B$, that is, an isomorphism of Boolean algebras from $B$ to $B$, with $g(a) = f(a)$ for all $a \in A$.

## Expansion

Let $a_1, \dots, a_n$ be the atoms of the finite Boolean algebra $A$. They are pairwise disjoint and have the join $1$, and $f(a_1), \dots, f(a_n)$ are the atoms of $A'$. For $a \in B$ with $a \ne 0$ the set $\{x \in B : x \le a\}$ is a Boolean algebra with greatest element $a$, in which the complement of $x$ is $a \wedge x'$. It is countable and atomless, and it has more than one element. Any two such algebras are isomorphic, so there are isomorphisms $g_i$ from $\{x : x \le a_i\}$ to $\{x : x \le f(a_i)\}$. The map $g(x) = g_1(x \wedge a_1) \vee \dots \vee g_n(x \wedge a_n)$ is an automorphism of $B$ with $g(a_i) = f(a_i)$ for all $i$. Every element of $A$ is a join of atoms of $A$, so $g$ extends $f$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Koppelberg's volume of the handbook for the countable atomless Boolean algebra and its homogeneity, compare the statement with it and give the place.

## Depends on

- [Boolean algebra](boolean-algebra.md)
- [Boolean subalgebras](boolean-subalgebras/boolean-subalgebras.md)
- [Isomorphism of Boolean algebras: a bijection preserving join, meet, complement, 0 and 1](../boolean-algebra-isomorphism.md)

## Proof depends on

- [Countable Atomless](nonempty-order-iso-of-countable-atomless.md), for the uniqueness up to isomorphism

## Sources

- S. Koppelberg, *Handbook of Boolean Algebras*, Volume 1, edited by J. D. Monk and R. Bonnet, North-Holland, 1989 (not read; unverified).
- S. Givant and P. Halmos, *Introduction to Boolean Algebras*, Undergraduate Texts in Mathematics, Springer, 2009 (not read; unverified).
