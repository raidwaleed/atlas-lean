# Nonempty heaps and group torsors

A *heap* is a set $H$ with a map $H \times H \times H \to H$, $(x, y, z) \mapsto [x, y, z]$, such that $[[x, y, z], u, v] = [x, y, [z, u, v]]$ and $[x, x, z] = z = [z, x, x]$ for all $x, y, z, u, v \in H$. Let $\mathsf{Heap}^+$ be the category of nonempty heaps, in which the arrows are the maps $f$ with $f([x, y, z]) = [f(x), f(y), f(z)]$.

Let $\mathsf{Tors}$ be the following category. Its objects are the pairs $(G, X)$ of a group $G$ and a nonempty set $X$ with a left action of $G$ such that for all $x, y \in X$ there is exactly one $g \in G$ with $x = gy$. An arrow $(G, X) \to (G', X')$ is a pair $(\varphi, f)$ of a group homomorphism $\varphi \colon G \to G'$ and a map $f \colon X \to X'$ with $f(gx) = \varphi(g) f(x)$ for all $g \in G$ and $x \in X$. Composition is componentwise.

For an object $(G, X)$ of $\mathsf{Tors}$ the set $X$ is a heap with the operation

$$[x, y, z] = gz, \qquad \text{where } g \in G \text{ is the element with } x = gy.$$

Sending $(G, X)$ to this heap and $(\varphi, f)$ to $f$ defines a functor $\mathsf{Tors} \to \mathsf{Heap}^+$, and this functor is an equivalence of categories.

## Expansion

The heap axioms follow from the uniqueness of the group elements. If $(\varphi, f)$ is an arrow and $x = gy$, then $f(x) = \varphi(g) f(y)$ and $f(gz) = \varphi(g) f(z)$, so $f$ is a map of heaps. If $f \colon X \to X'$ is a map of heaps between two objects of $\mathsf{Tors}$ and $x, y \in X$, then $f(gy) = f([gx, x, y]) = [f(gx), f(x), f(y)]$. So the element $\varphi(g) \in G'$ with $f(gx) = \varphi(g) f(x)$ does not depend on $x$, and $\varphi$ is a homomorphism. It is the only one for which $(\varphi, f)$ is an arrow, so the functor is full and faithful. Let $H$ be a nonempty heap and $e \in H$. The group $G$ with the underlying set $H$ and the operation $(x, y) \mapsto [x, e, y]$ acts on $H$ by left multiplication, and $(G, H)$ is sent to the heap $H$, because $[x, y, z]$ is the product of $x$, the inverse of $y$, and $z$ in this group. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Baer's article for the relation between heaps and groups, compare with it the description of heaps that is used here and give the place. Look also for a source that states the equivalence of categories.

## Depends on

- [Group](../../../../GroupTheory/group-basics/group.md)
- [Action of a monoid or a group on a set](../../../../GroupTheory/permutation-groups/group-actions/group-action.md)
- [Multiplication-preserving maps and group homomorphisms](../../../../GroupTheory/semigroups-and-monoids/group-homomorphism.md)
- [Category](../../../../CategoryTheory/categories-and-functors/category.md)
- [Functor](../../../../CategoryTheory/categories-and-functors/functor.md)
- [Equivalence of categories](../../../../CategoryTheory/categories-and-functors/isomorphisms-equivalences-and-transport/equivalence-of-categories.md)

## Proof depends on

- [Groups from heaps with a base point](groups-from-pointed-heaps.md)
- [A full, faithful and essentially surjective functor is an equivalence](../../../../CategoryTheory/categories-and-functors/isomorphisms-equivalences-and-transport/functor-as-equivalence.md)

## Sources

- R. Baer, *Zur Einführung des Scharbegriffs*, *Journal für die reine und angewandte Mathematik* 160 (1929), 199–207 (not read; unverified).
- T. Brzeziński, *Trusses: between braces and rings*, *Transactions of the American Mathematical Society* 372 (2019), 4149–4176 (not read; unverified).
