# The Cayley representation of a small category by sets of arrows

Fix a universe, and let $C$ be a small category in it, that is, a category whose objects form a set of this universe and whose arrows form a set of this universe. Every arrow has one source and one target, so arrows with different sources or targets are different. For an object $c$ of $C$ let $H(c)$ be the set of all arrows of $C$ with target $c$, from any source. For an arrow $f \colon c \to d$ of $C$ let

$$H(f) \colon H(c) \to H(d), \qquad g \mapsto f \circ g.$$

Then $H$ is a functor from $C$ to the category of sets and functions of this universe, and it is [faithful](functors-and-their-composition/full-faithful-functor.md): if $f, f' \colon c \to d$ are arrows of $C$ with $H(f) = H(f')$, then $f = f'$. Moreover, $H$ is injective on objects: if $H(c) = H(d)$, then $c = d$.

## Expansion

The unit laws and associativity in $C$ say that $H$ respects identities and composites. The identity $1_c$ is an element of $H(c)$, and $H(f)(1_c) = f$, so $H(f)$ determines $f$. The set $H(c)$ is not empty, and all its elements have the target $c$, so $H(c)$ determines $c$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Freyd and Scedrov for the Cayley representation of a category, compare the statement with it and give the place.

## Depends on

- [Category](category.md)
- [Functor](functor.md)
- [Full and faithful functors: F is full (faithful) if each map Hom(c, c') → Hom(Fc, Fc') it induces is surjective (injective)](functors-and-their-composition/full-faithful-functor.md)
- [Sets and functions as a category: definition](../examples-of-categories/the-category-of-sets/sets-and-functions-as-a-category/statement.md)

## Proof depends on

None.

## Sources

- P. J. Freyd and A. Scedrov, *Categories, Allegories*, North-Holland Mathematical Library 39, North-Holland, 1990 (not read; unverified).
