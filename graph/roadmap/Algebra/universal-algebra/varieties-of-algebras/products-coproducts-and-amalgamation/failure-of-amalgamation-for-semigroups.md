# Failure of the amalgamation property for semigroups

A class $\mathcal K$ of semigroups has the *amalgamation property* if for all $U, S, T \in \mathcal K$ and all injective homomorphisms $\alpha \colon U \to S$ and $\beta \colon U \to T$ there are a semigroup $W \in \mathcal K$ and injective homomorphisms $\varphi \colon S \to W$ and $\psi \colon T \to W$ with $\varphi \circ \alpha = \psi \circ \beta$.

Let $S = \{u, v, w, z, a\}$ and $T = \{u, v, w, z, b\}$ be sets with five elements each, with $a \ne b$. Define multiplications by

$$au = ua = v \ \text{ in } S, \qquad bv = vb = w \ \text{ in } T,$$

where every other product of two elements of $S$, and every other product of two elements of $T$, is $z$. Then $S$ and $T$ are commutative semigroups, and $U = \{u, v, w, z\}$ is a subsemigroup of both, with the same multiplication.

If $W$ is a semigroup and $\varphi \colon S \to W$ and $\psi \colon T \to W$ are homomorphisms that agree on $U$, then $\varphi(w) = \varphi(z)$. In particular $\varphi$ is not injective. So the class of all semigroups does not have the amalgamation property, and neither does the class of all finite semigroups, the class of all commutative semigroups or the class of all finite commutative semigroups.

## Expansion

In $S$ and in $T$ every product of three elements is $z$, with either bracketing, so both multiplications are associative. In $W$ one computes

$$\varphi(w) = \psi(v) \psi(b) = \varphi(a) \varphi(u) \psi(b) = \varphi(a) \psi(ub) = \varphi(a) \varphi(z) = \varphi(z),$$

because $w = vb$ in $T$, $v = au$ in $S$, $ub = z$ in $T$ and $az = z$ in $S$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Howie's book for an amalgam of semigroups that is not embeddable, compare the statement with it and give the place.

## Depends on

- [An associative binary operation on a set](../../../../GroupTheory/semigroups-and-monoids/monoid-structure-and-transport/semigroups/an-associative-binary-operation-on-a-set.md)
- [Multiplication-closed subsets](../../../../GroupTheory/semigroups-and-monoids/submonoids-and-subsemigroups/subsemigroups/multiplication-closed-subsets.md)
- [Multiplication-preserving maps and group homomorphisms](../../../../GroupTheory/semigroups-and-monoids/group-homomorphism.md)

## Proof depends on

None.

## Related topics

- [Semigroup rings preserve and reflect amalgam embeddability](../../../rings-and-fields/amalgams-of-finite-rings/semigroup-ring-amalgam-transfer.md)
- [Embeddability of amalgams of finite rings is undecidable](../../../rings-and-fields/amalgams-of-finite-rings/embeddability-of-amalgams-of-finite-rings.md)

## Sources

- J. M. Howie, *Fundamentals of Semigroup Theory*, London Mathematical Society Monographs, New Series 12, Oxford University Press, 1995 (not read; unverified).
