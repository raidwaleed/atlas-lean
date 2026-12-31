# Multiple transitivity of the symmetric group

Let $X$ be a set and $n$ a natural number. The [symmetric group](../../../automorphisms/automorphism-groups/symmetric-group.md) $\operatorname{Sym}(X)$ of all permutations of $X$ acts [transitively on ordered $n$-tuples of distinct points](../../../permutation-groups/finite-permutation-groups/multiply-transitive-groups/transitivity-on-tuples.md): given two such tuples $(x_1,\ldots,x_n)$ and $(y_1,\ldots,y_n)$, there is a permutation $\sigma$ of $X$ with $\sigma(x_i)=y_i$ for every $i$. No finiteness of $X$ is assumed; when $X$ has fewer than $n$ points there are no such tuples. For $n=2$ and $X=\{1,\ldots,m\}$ with $m\ge 2$, this is the double transitivity of $S_m$.

## Sources

- The mathlib Community, *mathlib4*, [`Equiv.Perm.isMultiplyPretransitive`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/MultipleTransitivity.lean#L519-L523 "Equiv.Perm.isMultiplyPretransitive").
