# Kraft's inequality for a prefix-free set of binary strings

Let $S\subseteq\{0,1\}^*$ be a set of finite binary strings that is *prefix-free*: no element of $S$ is a proper prefix of another element of $S$. Write $|\sigma|$ for the length of $\sigma$. Then

$$
\sum_{\sigma\in S}2^{-|\sigma|}\le 1,
$$

the sum of a possibly infinite family of nonnegative terms being the supremum of its finite subsums. The empty set gives the sum $0$, and no finiteness or countability assumption is made on $S$.

## Depends on

None.

## Proof depends on

- [A length constraint for uniquely decodable codes](a-length-constraint-for-uniquely-decodable-codes.md)

## Sources

- S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to Algorithms*, Cambridge University Press, 2014 (author copy), §7.3, Lemma 7.6, p. 90. <https://www.cs.huji.ac.il/~shais/UnderstandingMachineLearning/understanding-machine-learning-theory-algorithms.pdf>
- Author copy of Shalev-Shwartz and Ben-David (2014), `understanding-machine-learning-theory-algorithms.pdf`, SHA-256 5ad0c69c922e47e423f6b469e8cfbaf07beae6933185af746b670911a8d163f2, read; the locator follows its printed pages.
