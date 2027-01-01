# Convexity structures and their hull operators

Let $X$ be a set. A *convexity structure* on $X$ is a family $\mathcal{C}$ of subsets of $X$, called the convex sets, with the following properties:

- $\emptyset$ and $X$ belong to $\mathcal{C}$;
- the intersection of every nonempty subfamily of $\mathcal{C}$ belongs to $\mathcal{C}$;
- the union of every nonempty subfamily of $\mathcal{C}$ that is totally ordered by inclusion belongs to $\mathcal{C}$.

The *hull* $\operatorname{co}(S)$ of a set $S \subseteq X$ is the intersection of all convex sets that contain $S$. So it is the smallest convex set that contains $S$.

The map that sends a convexity structure on $X$ to its hull operator $\operatorname{co}$ is a bijection from the set of all convexity structures on $X$ onto the set of all maps $h$ from the subsets of $X$ to the subsets of $X$ such that, for all $S, S' \subseteq X$,

1. $S \subseteq h(S)$ and $h(h(S)) = h(S)$, and $S \subseteq S'$ implies $h(S) \subseteq h(S')$;
2. $h(\emptyset) = \emptyset$;
3. $h(S)$ is the union of the sets $h(F)$ for the finite subsets $F$ of $S$.

The inverse map sends $h$ to the family of the sets $S$ with $h(S) = S$.

## Expansion

For the hull operator of a convexity structure only property 3 needs an argument. It is clear for finite $S$. For infinite $S$ use induction on the cardinality of $S$: the set $S$ is the union of a family of subsets of smaller cardinality that is totally ordered by inclusion. The union of their hulls is convex by the third axiom, and it contains $S$, so it is $\operatorname{co}(S)$. Conversely, let $h$ have the three properties, and call $S$ convex if $h(S) = S$. The first two axioms follow from properties 1 and 2. If $S$ is the union of a nonempty totally ordered family of convex sets, then each finite subset $F$ of $S$ lies in one member of the family, which therefore contains $h(F)$. So $h(S) = S$ by property 3. The set $h(S)$ is the smallest convex set that contains $S$, so $h$ is the hull operator of this structure. Finally, a set is convex in a given convexity structure if and only if it is equal to its hull. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in van de Vel's book for the axioms of a convex structure and the description by hull operators, compare the axioms and the statement with it and give the place.

## Depends on

- [Closure operators on preorders](../../../Order/lattices-boolean-algebras/ideals-galois-connections-and-modular-lattices/closure-operators-on-preorders/closure-operators-on-preorders.md)

## Proof depends on

None.

## Related topics

- [Closure under finitary rules is a union of closures of finite subsets](../../../Order/lattices-boolean-algebras/ideals-galois-connections-and-modular-lattices/closure-under-finitary-rules.md)
- [The convex hull of a subset](../convex-hulls/convex-hull-operator.md), in spaces with weighted averages

## Sources

- M. L. J. van de Vel, *Theory of Convex Structures*, North-Holland Mathematical Library 50, North-Holland, 1993 (not read; unverified).
