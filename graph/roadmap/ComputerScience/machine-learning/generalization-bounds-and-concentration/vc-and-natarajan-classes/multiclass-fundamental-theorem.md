# Multiclass fundamental theorem (Natarajan bounds)

Let $H \subseteq [k]^X$ be nonempty with $k \ge 2$ finite and Natarajan dimension $d < \infty$, under 0-1 loss and the
measurability conditions of the source. There are absolute constants $C_1, C_2 > 0$ such that:

1. the uniform-convergence sample complexity is at most $\lceil C_2 (d \log k + \log(2/\delta))/\varepsilon^2 \rceil$,
   and the agnostic PAC sample complexity is at most $\lceil C_2 (d \log k + \log(1/\delta))/\varepsilon^2 \rceil$;
2. for $d \ge 1$ the realizable PAC sample complexity is at most
   $\lceil C_2 (d \log(k d/\varepsilon) + \log(1/\delta))/\varepsilon \rceil$; for $d = 0$ the class has one hypothesis and
   learning needs no samples;
3. for $d \ge 2$ and $\varepsilon$, $\delta$ below absolute constants, the agnostic and uniform-convergence sample
   complexities are at least $C_1 (d + \log(1/\delta))/\varepsilon^2$ and the realizable one is at least
   $C_1 (d + \log(1/\delta))/\varepsilon$, by reduction to the binary case.

Classes with $d \le 1$ need their own lower-bound conditions, and learning sample complexity is not the same as
uniform-convergence sample complexity.

## Expansion

The definitions and the counting results have pages, listed under Depends on and Proof depends on: N-shattering and the bound on the Natarajan dimension, which give the definition of shattering and of the Natarajan dimension in Shalev-Shwartz and Ben-David (2014, §29.1, Definitions 29.1–29.2, p. 403), and Natarajan's cardinality bound $|H|\le|X|^{\operatorname{Ndim}(H)}k^{2\operatorname{Ndim}(H)}$ for a finite domain (stated without proof in Shalev-Shwartz and Ben-David, 2014, §29.2.1, Lemma 29.4 (Natarajan), p. 404). What remains:

- for item 1, the VC dimension of the binary loss class $\{(x,y)\mapsto\mathbf 1[h(x)\ne y]:h\in H\}$ is $O(d\log k)$, from the full sum $\sum_{i\le d}\binom mi\binom k2^i$ of Natarajan's lemma; the uniform convergence of VC classes at the rate $(\text{VC dimension}+\log(2/\delta))/\varepsilon^2$ then gives the bound. The bound $m^dk^{2d}$ on the growth function together with one uniform deviation estimate is not enough, as it leaves an additional logarithmic factor;
- the realizable rate of item 2, separately, by an argument for hypotheses that agree with the sample;
- the lower bounds of item 3 by reduction to the binary case, with the conditions on $d$, $\varepsilon$ and $\delta$ of the statement.

## Depends on

- [N-shattering](../../pac-learning/sample-complexity-dimensions-compression-and-occam-bounds/sample-complexity-and-combinatorial-dimensions/natarajan-dimension-and-the-natarajan-lemma/nshatters.md)
- [Natarajan dimension at most d](../../pac-learning/sample-complexity-dimensions-compression-and-occam-bounds/sample-complexity-and-combinatorial-dimensions/natarajan-dimension-and-the-natarajan-lemma/ndim-le.md), for the Natarajan dimension

## Proof depends on

- [Natarajan's cardinality bound for multiclass classes on finite domains](../../pac-learning/sample-complexity-dimensions-compression-and-occam-bounds/sample-complexity-and-combinatorial-dimensions/multiclass-learning-dimensions/natarajan-cardinality-bound.md)
- [Natarajan's lemma](../../pac-learning/sample-complexity-dimensions-compression-and-occam-bounds/sample-complexity-and-combinatorial-dimensions/multiclass-learning-dimensions/natarajans-lemma.md), for the VC dimension of the loss class
- [VC classes have uniform convergence (upper half of the quantitative fundamental theorem)](vc-classes-have-uniform-convergence.md)

## Sources

- S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to Algorithms*, Cambridge University Press, 2014 (author copy), Theorem 29.3 (the multiclass fundamental theorem) and Section 29.2.1 (lower bounds by reduction to the binary theorem; upper bounds along Chapter 28 with the Natarajan lemma). The source states its lower bounds without the nondegeneracy conditions of item 3, which they need. <https://www.cs.huji.ac.il/~shais/UnderstandingMachineLearning/understanding-machine-learning-theory-algorithms.pdf>
