# The two-triple test for equal finite uniform support sizes

All random variables here take values in countable sets, finite or infinite. For such a variable $A$ with probabilities $p(a)$, its support is the set of $a$ with $p(a)>0$, and its entropy in bits is $-\sum_{a:p(a)>0}p(a)\log_2 p(a)$. The variable $A$ is called uniform on a finite support when its support is finite, with $m$ elements, and $p(a)=1/m$ for each $a$ in it. Write $T(A,B,C)$ when the three variables $A,B,C$ are pairwise independent and each is almost surely a function of the other two.

Let $Y,Z$ be jointly distributed random variables with finite entropies. Then $Y$ and $Z$ are both uniform on finite supports of the same size if and only if their joint law has the following extension, a condition denoted by $E(Y,Z)$: on one countable probability space, not necessarily the one on which $Y$ and $Z$ are given, there are random variables $Y',Z',U,V,W$ such that

- $(Y',Z')$ has the same joint law as $(Y,Z)$,
- $U,V,W$ have finite entropies, and
- $T(Y',U,V)$ and $T(Z',U,W)$ hold.

No independence between $Y$ and $Z$ is assumed.

See [Discrete Shannon entropy](../../entropy-and-mutual-information/entropy-rate-of-stationary-processes/entropy-bits.md) for the entropy in bits of a law that may have infinite support, and [The three-variable entropy predicate forces uniform variables of one support size](the-triple-predicate-forces-uniform-variables.md) for the variables of a single triple.

## Sources

- C. T. Li, "The undecidability of conditional affine information inequalities and conditional independence implication with a binary constraint", IEEE Transactions on Information Theory 68 (2022), 7685–7701, doi:10.1109/TIT.2022.3190800; arXiv:2104.05634v4, Section IV-A, equation (1), p. 5, and Section V-A, proof of Theorem 2, p. 13.
