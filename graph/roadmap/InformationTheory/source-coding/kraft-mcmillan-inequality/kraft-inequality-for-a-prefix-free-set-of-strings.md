# Kraft's inequality for a prefix-free set of words

Let $A$ be a finite nonempty alphabet with $q$ letters, and let $S\subseteq A^*$ be a set of finite words that is *prefix-free*: no element of $S$ is a proper prefix of another element of $S$. Write $|\sigma|$ for the length of $\sigma$. Then

$$
\sum_{\sigma\in S}q^{-|\sigma|}\le 1,
$$

the sum of a possibly infinite family of nonnegative terms being the supremum of its finite subsums. The empty set gives the sum $0$, and no finiteness or countability assumption is made on $S$.

In particular, for a prefix-free set $S\subseteq\{0,1\}^*$ of binary strings, $\sum_{\sigma\in S}2^{-|\sigma|}\le1$.

## Remarks

The family is summable: see [`InformationTheory.IsPrefixFree.summable_one_div_card_pow_length`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/InformationTheory/Coding/Kraft.lean#L64) in Mathlib. So the infinite sum in Mathlib's theorem is the supremum of the finite subsums, as above. This is not part of the formal statement.

## Sources

- Mathlib, [`InformationTheory.IsPrefixFree.tsum_one_div_card_pow_length_le_one`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/InformationTheory/Coding/Kraft.lean#L71), for a prefix-free set of words over any finite nonempty alphabet.
- S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to Algorithms*, Cambridge University Press, 2014 (author copy), §7.3, Lemma 7.6, p. 90. <https://www.cs.huji.ac.il/~shais/UnderstandingMachineLearning/understanding-machine-learning-theory-algorithms.pdf>
- Author copy of Shalev-Shwartz and Ben-David (2014), `understanding-machine-learning-theory-algorithms.pdf`, SHA-256 5ad0c69c922e47e423f6b469e8cfbaf07beae6933185af746b670911a8d163f2, read; the locator follows its printed pages.
