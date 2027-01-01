# Uniquely complemented modular lattices

Let $L$ be a [bounded lattice](../../bounded-lattice.md) with least element $0$ and greatest element $1$; it may have only one element. Suppose that $L$ is [modular](../../ideals-galois-connections-and-modular-lattices/modularity-of-a-lattice/modular-lattice.md) and that each element of $L$ has exactly one [complement](../../lattice-complement.md). Then $L$ is distributive, and so it is a [Boolean algebra](../../boolean-and-heyting-algebras/boolean-algebra.md).

## Expansion

Suppose that $L$ is not distributive. Since $L$ is modular, it has no sublattice $N_5$, so it has a sublattice $M_3$. Let $o$ and $i$ be the least and the greatest element of this sublattice and $a$, $b$, $c$ its other elements. Let $p$ be the complement of $i$ and put $r = p \vee o$. The modular law gives $i \wedge r = (i \wedge p) \vee o = o$, and $i \vee r = 1$. Put $s = b \vee r$ and $t = c \vee r$. The modular law gives $i \wedge s = b \vee (i \wedge r) = b$ and in the same way $i \wedge t = c$, so $s \ne t$. Moreover $a \wedge s = a \wedge i \wedge s = a \wedge b = o$ and $a \vee s = a \vee b \vee r = i \vee r = 1$, and the same holds for $t$. Now let $q$ be the complement of $o$. Then $a \wedge (s \wedge q) = o \wedge q = 0$. The modular law gives $o \vee (s \wedge q) = (o \vee q) \wedge s = s$, and since $o \le a$, this gives $a \vee (s \wedge q) = a \vee s = 1$. So $s \wedge q$ is a complement of $a$, and in the same way $t \wedge q$ is one. They are different, because $o \vee (s \wedge q) = s$ and $o \vee (t \wedge q) = t$. This contradicts the hypothesis. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Birkhoff and Ward and in Grätzer's book for uniquely complemented lattices that are modular, compare the statement with them and give the places.

## Depends on

- [Bounded lattice: a lattice with a least element 0 and a greatest element 1](../../bounded-lattice.md)
- [Modular lattice](../../ideals-galois-connections-and-modular-lattices/modularity-of-a-lattice/modular-lattice.md)
- [Complement of an element a in a bounded lattice: an element b with a ∧ b = 0 and a ∨ b = 1](../../lattice-complement.md)
- [Distributive lattice: a lattice in which x ∧ (y ∨ z) = (x ∧ y) ∨ (x ∧ z) for all x, y, z](../../distributive-lattice.md)
- [Boolean algebra](../../boolean-and-heyting-algebras/boolean-algebra.md)

## Proof depends on

- [A lattice is distributive exactly when it has no sublattice $M_3$ or $N_5$](../../lattices-sublattices-and-lattice-homomorphisms/a-lattice-is-distributive-exactly-when-it-has-no-sublattice-m3-or-n5.md), for the sublattice $M_3$ of a modular lattice that is not distributive

## Related topics

- [Complements in a bounded distributive lattice are unique](../../boolean-and-heyting-algebras/distributive-lattice-complement-unique.md)

## Sources

- G. Birkhoff and M. Ward, *A characterization of Boolean algebras*, Annals of Mathematics (2) 40 (1939), 609–610 (not read; unverified).
- G. Grätzer, *Lattice Theory: Foundation*, Birkhäuser, 2011 (not read; unverified).
