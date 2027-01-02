# Primary decomposition in a Noether lattice

A Noether lattice is a [multiplicative lattice](principal-elements.md) $L$ that is [modular](../../../Order/lattices-boolean-algebras/ideals-galois-connections-and-modular-lattices/modularity-of-a-lattice/modular-lattice.md), in which every ascending chain $A_1 \le A_2 \le \cdots$ is constant from some index on, and in which every element is a join of principal elements. Let $L$ be a Noether lattice with greatest element $I$.

An element $P \ne I$ is called prime if $AB \le P$ implies $A \le P$ or $B \le P$. An element $Q \ne I$ is called primary if $AB \le Q$ implies that $A \le Q$ or $B^n \le Q$ for some $n \ge 1$. The radical $\sqrt{A}$ of $A \in L$ is the join of all $X \in L$ with $X^n \le A$ for some $n \ge 1$.

1. The radical of a primary element is prime.
2. Every $A \in L$ has an irredundant primary decomposition: there are $r \ge 0$ and primary elements $Q_1, \dots, Q_r$ with

    $$A = Q_1 \wedge \dots \wedge Q_r,$$

    such that the primes $\sqrt{Q_1}, \dots, \sqrt{Q_r}$ are distinct and no $Q_i$ can be left out. For $A = I$ one has $r = 0$, and the empty meet is $I$.
3. The set $\{\sqrt{Q_1}, \dots, \sqrt{Q_r}\}$ is the same for all irredundant primary decompositions of $A$. It is the set of all prime elements of the form $\sqrt{A : E}$ with a principal element $E$.

## Expansion

By the chain condition, every element is a finite meet of elements that are different from $I$ and not a meet of two strictly larger elements. Such an element $Q$ is primary. To see this, let $AE \le Q$ with $E$ principal and $A \not\le Q$, and choose $n \ge 1$ with $Q : E^n = Q : E^{n+1}$. Since $E^n$ is principal, the modular law gives $(Q \vee A) \wedge (Q \vee E^n) = Q$, so $E^n \le Q$. The case of a general second factor follows, since it is a join of finitely many principal elements. Primary elements with the same radical have a primary meet with this radical, and this gives an irredundant decomposition. For the third claim, $Q_i : E$ is $I$ if $E \le Q_i$, and otherwise it lies between $Q_i$ and $\sqrt{Q_i}$. So $\sqrt{A : E}$ is the meet of the $\sqrt{Q_i}$ with $E \not\le Q_i$. If it is prime, it is one of them. For given $i$, a principal $E$ below all $Q_j$ with $j \ne i$ and not below $Q_i$ exists, and for it $\sqrt{A : E} = \sqrt{Q_i}$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Dilworth's article for the definition of a Noether lattice, for the primary decompositions and for the uniqueness of the associated primes, compare the statement with it and give the places.

## Depends on

- [Principal elements of a multiplicative lattice](principal-elements.md)
- [Modular lattice](../../../Order/lattices-boolean-algebras/ideals-galois-connections-and-modular-lattices/modularity-of-a-lattice/modular-lattice.md)

## Proof depends on

- [Principal elements of a multiplicative lattice](principal-elements.md)

## Related topics

- [First uniqueness theorem for primary decomposition](../../../RingTheory/noetherian-and-artinian-rings/primary-decomposition/first-uniqueness.md)
- [Irreducible ideals in a Noetherian ring are primary](../../../RingTheory/noetherian-and-artinian-rings/primary-decomposition/irreducible-implies-primary.md)

## Sources

- R. P. Dilworth, Abstract commutative ideal theory, *Pacific Journal of Mathematics* 12 (1962), 481–498 (not read; unverified).
