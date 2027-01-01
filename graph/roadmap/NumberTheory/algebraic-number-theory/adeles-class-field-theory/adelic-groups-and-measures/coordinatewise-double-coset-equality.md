# Coordinatewise equality of double cosets in a restricted product

Let $I$ be a set. For each $i\in I$ let $H_i$ and $K_i$ be [subgroups](../../../../GroupTheory/group-basics/subgroup.md) of a group $G_i$.
Let $G$ consist of the tuples in $\prod_{i\in I}G_i$ whose coordinates belong to $K_i$
for all but [finitely many](../../../../SetTheory/finite-sets/finite-set.md) $i$, with coordinatewise operations. Put
$H=G\cap\prod_{i\in I}H_i$ and $K=\prod_{i\in I}K_i$.

For $g,g'\in G$ one has

$$
HgK=Hg'K \quad\Longleftrightarrow\quad
H_i g_i K_i=H_i g'_i K_i\quad\text{for every }i\in I.
$$

If $I$ is empty, both tuples are the empty tuple and the coordinate condition is vacuous.

For the sets $HgK$ see [The set of two-sided translates of an element](../../../../GroupTheory/group-basics/coset-spaces-and-quotient-groups/double-cosets/the-set-of-two-sided-translates-of-an-element.md);
for the finite set of indices with $g_i\notin K_i$ see
[Support of an element of a restricted product](../../../../Topology/general-topology/restricted-products-of-topological-spaces/support-finset.md).

See also
[Intersecting double cosets of subgroups coincide](../../../../GroupTheory/group-basics/coset-spaces-and-quotient-groups/double-cosets/intersecting-double-cosets-of-subgroups-coincide.md) and
[The union of two finite sets is finite](../../../../SetTheory/finite-sets/finiteness-of-subsets-and-ranges/finite-union-product-finite.md).

## Proof sketch

(outline; not compared with the source's proof)

Separate the projection of global representatives from the construction of left and right
factors for $g'$ from the local equalities. The left factor must belong to the restricted
product as well as to $\prod_i H_i$.

## Sources

The equality criterion is derived here. The definitions of double cosets and support are
those of the pages linked above.
