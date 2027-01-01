# In an argumentation framework, every admissible set lies in a preferred extension

Let $\mathrm{AF}$ be an [argumentation framework](abstract-argumentation-framework.md). Every admissible set of $\mathrm{AF}$ is contained in some preferred extension of $\mathrm{AF}$, that is, in an admissible set that is maximal under inclusion among the admissible sets.

See [Every argumentation framework has a preferred extension](argumentation-frameworks-have-preferred-extensions.md) for the existence of a preferred extension.

## Proof sketch

Let $S$ be admissible and let $\mathcal P$ be the set of admissible sets containing $S$, ordered by inclusion. A nonempty chain of members of $\mathcal P$ is a directed family of admissible sets, so it has a least upper bound among [the admissible sets](admissible-sets-form-a-complete-partial-order.md). This bound contains $S$, hence is a member of $\mathcal P$ and an upper bound of the chain; $S$ bounds the empty chain. By [Zorn's lemma](../../../Order/ordered-sets/chains-directed-sets-and-maximality/zorns-lemma.md), $\mathcal P$ has a maximal element. An admissible set that contains this element contains $S$, so it is a member of $\mathcal P$; hence the element is maximal among all admissible sets, that is, a preferred extension.

## Sources

- P. M. Dung, "On the acceptability of arguments and its fundamental role in nonmonotonic reasoning, logic programming and n-person games", *Artificial Intelligence* 77(2) (1995), 321–357, doi:[10.1016/0004-3702(94)00041-X](https://doi.org/10.1016/0004-3702(94)00041-X), §2.1: Theorem 11(2) (p. 327).
