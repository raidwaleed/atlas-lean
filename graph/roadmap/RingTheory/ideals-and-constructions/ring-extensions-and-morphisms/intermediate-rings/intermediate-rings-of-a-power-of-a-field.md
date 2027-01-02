# Intermediate rings of a finite power of a field and partitions

Let $k$ be a field and $I$ a nonempty finite set. Let $k^I$ be the ring of all functions $I \to k$ with pointwise operations, and identify $k$ with the subring of constant functions. For a partition $\pi$ of $I$ into nonempty blocks put

$$A_\pi = \{ f \in k^I : f \text{ is constant on each block of } \pi \}.$$

Then $\pi \mapsto A_\pi$ is a bijection from the set of partitions of $I$ onto the set of subrings $A$ of $k^I$ with $k \subseteq A$. For two partitions $\pi$ and $\rho$ of $I$, one has $A_\rho \subseteq A_\pi$ if and only if every block of $\pi$ is contained in a block of $\rho$. The inverse map sends a ring $A$ to the partition into the classes of the equivalence relation

$$i \sim j \iff f(i) = f(j) \text{ for all } f \in A.$$

## Expansion

Each $A_\pi$ is a subring that contains the constants, and the relation that belongs to it has the blocks of $\pi$ as its classes, because the indicator function of each block lies in $A_\pi$. Let $A$ be a ring between $k$ and $k^I$, and let $\pi$ be the partition into the classes of its relation. Then $A \subseteq A_\pi$. If $B$ and $B'$ are two different classes, some $f \in A$ has different values $b$ on $B$ and $b'$ on $B'$, and $(f - b') / (b - b')$ is an element of $A$ with the value $1$ on $B$ and $0$ on $B'$. The product of these elements over all $B' \ne B$, read as $1$ if $B$ is the only class, is the indicator function of $B$. So $A$ contains the indicator functions of all classes, and their linear combinations over $k$ form $A_\pi$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Dobbs, Picavet and Picavet-L'Hermitte for the rings between a field and a finite power of it, compare the statement with it and give the place.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Subring containing the identity](../../../../Algebra/rings-and-fields/subring-with-identity.md)
- [Product of a family of commutative rings](../../products-of-rings-and-fields/product-of-commutative-rings.md)
- [Partition of a set into nonempty pairwise disjoint blocks](../../../../SetTheory/sets-functions-relations/set-partition.md)

## Proof depends on

None.

## Related topics

- [Three types of minimal ring extension over a field](../../../integral-extensions/minimal-ring-extensions/over-a-field.md)

## Sources

- D. E. Dobbs, G. Picavet and M. Picavet-L'Hermitte, *Characterizing the ring extensions that satisfy FIP or FCP*, *Journal of Algebra* 371 (2012), 391–429 (not read; unverified).
