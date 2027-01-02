# Complete ultrafilters on a successor cardinal

The axiom of choice is assumed. Let $\lambda$ be an infinite cardinal and let $\kappa = \lambda^+$ be its successor cardinal, identified with the set of the ordinals below its initial ordinal. An ultrafilter $U$ on the set $\kappa$, that is, an [ultrafilter](../../Order/filters/ultrafilter.md) in the Boolean algebra of all subsets of $\kappa$, is *$\kappa$-complete* if the intersection of every nonempty family of fewer than $\kappa$ members of $U$ belongs to $U$. It is *principal* if $\{\rho\} \in U$ for some $\rho \in \kappa$.

Every $\kappa$-complete ultrafilter on $\kappa$ is principal.

## Expansion

Suppose that $U$ is a $\kappa$-complete ultrafilter on $\kappa$ that is not principal. Then the complement of every subset of $\kappa$ with at most $\lambda$ elements belongs to $U$. Choose for each $\rho < \kappa$ an injective map $f_\rho \colon \rho \to \lambda$; the axiom of choice is used here. For $\xi < \lambda$ and $\alpha < \kappa$ put $A^\xi_\alpha = \{\rho < \kappa : \rho > \alpha, \ f_\rho(\alpha) = \xi\}$. For fixed $\alpha$ the union of the $\lambda$ sets $A^\xi_\alpha$ is $\{\rho < \kappa : \rho > \alpha\}$, which belongs to $U$. So one of them belongs to $U$, since otherwise the intersection of their complements would belong to $U$. Let $h(\alpha)$ be the least $\xi$ with $A^\xi_\alpha \in U$. Since $\lambda < \kappa$, there are $\alpha \ne \beta$ with $h(\alpha) = h(\beta) = \xi$. But $A^\xi_\alpha$ and $A^\xi_\beta$ are disjoint, because every $f_\rho$ is injective, and two members of $U$ are not disjoint. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Ulam's article for the matrix of sets and its consequence for measures with two values on a successor cardinal, compare the statement with it and give the place.

## Depends on

- [Cardinals as types up to bijection](../cardinal-arithmetic/cardinal-numbers-and-cardinality/cardinals-as-types-up-to-bijection.md)
- [Ultrafilter in a Boolean algebra](../../Order/filters/ultrafilter.md), for ultrafilters on a set

## Proof depends on

None.

## Related topics

- [Ulam's splitting of stationary subsets of a successor cardinal](clubs-and-stationary-sets-in-well-orders/ulam-splitting-of-stationary-sets.md)
- [Measurable cardinal](../large-cardinals/measurable-cardinal.md)

## Sources

- S. Ulam, "Zur Masstheorie in der allgemeinen Mengenlehre", *Fundamenta Mathematicae* 16 (1930), 140–150 (not read; unverified).
- T. Jech, *Set Theory*, third millennium edition, Springer Monographs in Mathematics, Springer, 2003 (not read; unverified).
