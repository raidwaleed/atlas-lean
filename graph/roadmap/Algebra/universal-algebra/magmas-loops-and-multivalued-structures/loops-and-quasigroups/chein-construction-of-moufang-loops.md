# Chein's construction of Moufang loops from groups

Let $G$ be a group, written multiplicatively, and let $Gu = \{ gu : g \in G \}$ be a second copy of the set $G$, disjoint from $G$, where $gu$ is the copy of $g$. On the disjoint union $M = G \cup Gu$ define a binary operation by

$$g \cdot h = gh, \qquad g \cdot (hu) = (hg)u, \qquad (gu) \cdot h = (gh^{-1})u, \qquad (gu) \cdot (hu) = h^{-1}g$$

for $g, h \in G$, where the products and inverses on the right sides are those of $G$.

Then $M$ is a Moufang loop, and its identity is the identity of $G$. The operation of $M$ is associative if and only if $G$ is abelian.

Here a loop is a set with a binary operation and an identity element in which for all $a, b$ each of the equations $a \cdot x = b$ and $y \cdot a = b$ has exactly one solution, and a loop is a Moufang loop if $z \cdot (x \cdot (z \cdot y)) = ((z \cdot x) \cdot z) \cdot y$ for all $x, y, z$.

## Expansion

The four formulas show that the two equations have unique solutions. The Moufang identity is checked in the eight cases in which each of $x$, $y$ and $z$ lies in $G$ or in $Gu$. For example, for $z = gu$, $x = hu$ and $y = ku$ with $g, h, k \in G$ both sides are $k^{-1} g h^{-1} g$. Let $1$ be the identity of $G$. If the operation of $M$ is associative, then for $g, h \in G$ the elements $g \cdot (h \cdot (1u)) = (hg)u$ and $(g \cdot h) \cdot (1u) = (gh)u$ are equal, so $G$ is abelian. If $G$ is abelian, then the formulas are those of the semidirect product of $G$ with a group of order two whose element different from the identity acts on $G$ by $g \mapsto g^{-1}$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Chein's article for the construction of a Moufang loop from a group, compare the statement and the formulas with it and give the place.

## Depends on

- [Group](../../../../GroupTheory/group-basics/group.md)
- [Abelian group](../../../../GroupTheory/group-basics/abelian-group.md)
- [Equational quasigroups](../../../../GroupTheory/varieties-and-equations/varieties-of-groups/varieties-of-quasigroups-isotopic-to-groups/quasigroup-ops.md)
- [The Moufang identities in a loop](moufang-identities-in-a-loop.md)

## Proof depends on

- [Semidirect product of groups](../../../../GroupTheory/extensions-and-cohomology/semidirect-products-and-split-extensions/semidirect-product.md)

## Sources

- O. Chein, *Moufang loops of small order. I*, *Transactions of the American Mathematical Society* 188 (1974), 31–51 (not read; unverified).
