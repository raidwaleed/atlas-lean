# Semidistributivity of free lattices

Let $F$ be a [free lattice](../../../../Logic/model-theory/undecidable-theories/theories-of-lattices/free-lattices.md) on a nonempty set $X$ of generators, finite or infinite. Then $F$ is *semidistributive*, that is, for all $a, b, c \in F$:

1. if $a \vee b = a \vee c$, then $a \vee b = a \vee (b \wedge c)$;
2. if $a \wedge b = a \wedge c$, then $a \wedge b = a \wedge (b \vee c)$.

## Expansion

The lattice $F$ with the reversed order is also free on $X$, so it is enough to show the first law. Let $u = a \vee b = a \vee c$, and among the lattice terms with the value $u$ choose one of least length. Up to brackets it has the form $t_1 \vee \dots \vee t_n$ with $n \ge 1$, where each $t_i$ is a variable or a term $r_i \wedge s_i$. Write $t_i$, $r_i$ and $s_i$ also for the values. Then $t_i \le u = a \vee b$. If $t_i$ is a variable, then $t_i \le a$ or $t_i \le b$ by Whitman's conditions. If $t_i = r_i \wedge s_i$, they give $r_i \le u$ or $s_i \le u$ or $t_i \le a$ or $t_i \le b$. But $r_i \le u$ is impossible: as $t_i \le r_i \le u$, the term with $r_i$ in the place of $t_i$ would also have the value $u$, and it is shorter. For the same reason $s_i \le u$ is impossible. So $t_i \le a$ or $t_i \le b$ for every $i$, and in the same way $t_i \le a$ or $t_i \le c$. Hence $t_i \le a$ or $t_i \le b \wedge c$, and so $u \le a \vee (b \wedge c) \le a \vee b = u$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Jónsson's article and in the book of Freese, Ježek and Nation for the semidistributive laws in free lattices, compare the statement with them and give the places.

## Depends on

- [Free lattices](../../../../Logic/model-theory/undecidable-theories/theories-of-lattices/free-lattices.md), for the lattice $F$

## Proof depends on

- [Canonical form in a free lattice](../../../../Logic/model-theory/undecidable-theories/theories-of-lattices/canonical-form-in-a-free-lattice.md), for lattice terms, their length and terms of least length
- [Dual of a partially ordered set](../../../ordered-sets/dual-partial-order.md), for the reversed order
- [Whitman's conditions in a free lattice](../../../../Logic/model-theory/undecidable-theories/theories-of-lattices/whitman-conditions-in-a-free-lattice.md), for the inequalities $t_i \le a \vee b$ and $t_i \le a \vee c$

## Related topics

- [Distributive lattice: a lattice in which x ∧ (y ∨ z) = (x ∧ y) ∨ (x ∧ z) for all x, y, z](../../distributive-lattice.md), for a stronger law

## Sources

- B. Jónsson, *Sublattices of a free lattice*, Canadian Journal of Mathematics 13 (1961), 256–264 (not read; unverified).
- R. Freese, J. Ježek and J. B. Nation, *Free Lattices*, Mathematical Surveys and Monographs 42, American Mathematical Society, 1995 (not read; unverified).
