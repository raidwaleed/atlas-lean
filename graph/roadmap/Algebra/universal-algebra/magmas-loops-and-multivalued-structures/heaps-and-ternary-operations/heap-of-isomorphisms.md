# The heap of isomorphisms between two objects

Let $X$ and $Y$ be two isomorphic objects of a locally small category, that is, a category in which the morphisms between any two objects form a set, and let $I$ be the set of all isomorphisms $X \to Y$. Let $\operatorname{Aut}(X)$ and $\operatorname{Aut}(Y)$ be the groups of isomorphisms $X \to X$ and $Y \to Y$, with the composite $a \circ b$ as the product $ab$. For $f, g, h \in I$ put

$$[f, g, h] = f \circ g^{-1} \circ h \in I.$$

Then the following hold.

1. The set $I$ with this operation is a heap: $[[f, g, h], k, l] = [f, g, [h, k, l]]$ and $[f, f, h] = h = [h, f, f]$ for all $f, g, h, k, l \in I$.
2. The group $\operatorname{Aut}(Y)$ acts on $I$ from the left by $(b, f) \mapsto b \circ f$, and the group $\operatorname{Aut}(X)$ acts on $I$ from the right by $(f, a) \mapsto f \circ a$. The two actions commute: $(b \circ f) \circ a = b \circ (f \circ a)$. For all $f, g \in I$ there are exactly one $b \in \operatorname{Aut}(Y)$ with $f = b \circ g$ and exactly one $a \in \operatorname{Aut}(X)$ with $f = g \circ a$.
3. For $f, g, h \in I$ the element $[f, g, h]$ is $b \circ h$ for the $b \in \operatorname{Aut}(Y)$ with $f = b \circ g$, and it is $f \circ a$ for the $a \in \operatorname{Aut}(X)$ with $h = g \circ a$.

## Expansion

All claims follow from the associative law of composition and from $g \circ g^{-1} = 1_Y$ and $g^{-1} \circ g = 1_X$. In item 2 one has $b = f \circ g^{-1}$ and $a = g^{-1} \circ f$, and in item 3 one has $b = f \circ g^{-1}$ and $a = g^{-1} \circ h$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Baer's article for the ternary operation on the bijections between two sets, compare the statement with it and give the place. Look also for a source that states it for the isomorphisms between two objects of a category.

## Depends on

- [Category](../../../../CategoryTheory/categories-and-functors/category.md)
- [Isomorphisms between objects: definition](../../../../CategoryTheory/categories-and-functors/isomorphisms-equivalences-and-transport/isomorphisms-between-objects/statement.md)
- [Group](../../../../GroupTheory/group-basics/group.md)
- [Action of a monoid or a group on a set](../../../../GroupTheory/permutation-groups/group-actions/group-action.md)

## Proof depends on

None.

## Related topics

- [Nonempty heaps and group torsors](nonempty-heaps-and-group-torsors.md)

## Sources

- R. Baer, *Zur Einführung des Scharbegriffs*, *Journal für die reine und angewandte Mathematik* 160 (1929), 199–207 (not read; unverified).
