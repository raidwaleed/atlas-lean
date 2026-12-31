# Meets distribute over existing joins in a Boolean algebra

Let $A$ be a Boolean algebra or, more generally, a generalized Boolean algebra (a distributive lattice with a least element and relative complements). Suppose $X\subseteq A$ has a join $b=\bigvee X$ in $A$. For every $a\in A$, the set $\{a\wedge x : x\in X\}$ has a join in $A$, and

$$
a\wedge\bigvee X=\bigvee\{a\wedge x : x\in X\}.
$$

This includes $X=\varnothing$. Neither a greatest element nor completeness is required.

## Sources

- The result for generalized Boolean algebras is derived here from Mathlib's `sdiff_sdiff_right'` and `GaloisConnection.isLUB_l_image`.

- W. H. Holliday and T. Litak, "Complete Additivity and Modal Incompleteness", *The Review of Symbolic Logic* 12(3), 487–535 (2019), <https://doi.org/10.1017/S1755020317000259>. Locators are to the authors’ copy dated June 15, 2019, <https://arxiv.org/abs/1809.07542v2>: the proof of Theorem 4.2, p. 16, which applies this join-infinite distributive law to a join that exists in a Boolean algebra with operators, noting that it holds in every Boolean algebra.
