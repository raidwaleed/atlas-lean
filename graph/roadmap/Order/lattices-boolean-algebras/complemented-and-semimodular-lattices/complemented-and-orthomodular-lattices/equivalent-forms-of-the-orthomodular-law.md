# Equivalent forms of the orthomodular law in an ortholattice

An *ortholattice* is a bounded lattice $L$ with a map $x \mapsto x'$ from $L$ to $L$ such that $x'' = x$ and $x \wedge x' = 0$ for all $x \in L$, and such that $x \le y$ implies $y' \le x'$. An order-reversing involution exchanges upper and lower bounds, hence joins and meets, and $0$ and $1$. So also $x \vee x' = 1$ for all $x$, and $(x \wedge y)' = x' \vee y'$ and $(x \vee y)' = x' \wedge y'$ for all $x$ and $y$. It may have only one element. A *subortholattice* of $L$ is a subset that contains $0$ and $1$ and is closed under $\wedge$, $\vee$ and $x \mapsto x'$.

The *hexagon* is the ortholattice with the six elements $0, x, y, x', y', 1$, in which $0 < x < y < 1$ and $0 < y' < x' < 1$, and in which $x$ and $y$ are incomparable to $x'$ and $y'$.

Let $L$ be an ortholattice. Then the following are equivalent:

1. $L$ is *orthomodular*: $b = a \vee (b \wedge a')$ for all $a, b \in L$ with $a \le b$;
2. for all $a, b \in L$ with $a \le b$ and $b \wedge a' = 0$ one has $a = b$;
3. no subortholattice of $L$ is isomorphic to the hexagon.

## Expansion

The first condition clearly implies the second one. Conversely, let $a \le b$ and put $c = a \vee (b \wedge a')$. Then $c \le b$, and $b \wedge c' = b \wedge a' \wedge (b \wedge a')' = 0$, so the second condition gives $c = b$. In the hexagon $x < y$ and $y \wedge x' = 0$, so the second condition excludes it. Now suppose that the second condition fails, and let $a < b$ with $b \wedge a' = 0$. Taking complements gives $b' \vee a = 1$. From $a \le b$ one gets $a \wedge b' = 0$ and $b \vee a' = 1$. Since also $b' < a'$, the set $\{0, a, b, a', b', 1\}$ is closed under $\wedge$, $\vee$ and $x \mapsto x'$. One has $a \ne 0$, because $a = 0$ would give $b = b \wedge a' = 0$, and $b \ne 1$, because $b = 1$ would give $a' = b \wedge a' = 0$ and $a = 1$. So $a$, $b$, $a'$ and $b'$ are all different from $0$ and $1$. An element of $\{a, b\}$ and one of $\{a', b'\}$ have the meet $0$ and the join $1$, so they are incomparable. Hence the six elements are different, and they form a hexagon. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Kalmbach's book for the equivalent forms of the orthomodular law and the hexagon, compare the list of conditions with it and give the place.

## Depends on

- [A finitely presented modular ortholattice with unsolvable word problem](../../ideals-galois-connections-and-modular-lattices/decision-problems-for-modular-lattices/word-problem-for-modular-ortholattices.md), for the definition of an ortholattice
- [Bounded lattice: a lattice with a least element 0 and a greatest element 1](../../bounded-lattice.md)
- [Sublattices](../../lattices-sublattices-and-lattice-homomorphisms/sublattices/sublattices.md), for the closure under $\wedge$ and $\vee$

## Proof depends on

None.

## Related topics

- [Modular lattice](../../ideals-galois-connections-and-modular-lattices/modularity-of-a-lattice/modular-lattice.md)

## Sources

- G. Kalmbach, *Orthomodular Lattices*, London Mathematical Society Monographs 18, Academic Press, 1983 (not read; unverified).
- L. Beran, *Orthomodular Lattices: Algebraic Approach*, D. Reidel, 1985 (not read; unverified).
