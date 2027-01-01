# Product-expansion of a pair of codes

Let $C_1 \subseteq \mathbb{F}_2^{n_1}$ and $C_2 \subseteq \mathbb{F}_2^{n_2}$ be binary linear codes, with lengths $n_1, n_2 \ge 0$, and let $\rho$ be a real number. View words of length $n_1 n_2$ as $n_1 \times n_2$ matrices, so that $C_1 \otimes \mathbb{F}_2^{n_2}$ consists of the matrices whose columns lie in $C_1$ and $\mathbb{F}_2^{n_1} \otimes C_2$ of the matrices whose rows lie in $C_2$. The pair $(C_1, C_2)$ is *$\rho$-product-expanding* if every $x$ in the [dual tensor code](dual-tensor-code.md) $C_1 \boxplus C_2 = C_1 \otimes \mathbb{F}_2^{n_2} + \mathbb{F}_2^{n_1} \otimes C_2$ (see [Dual tensor code as a sum of tensor codes](dual-tensor-code-as-a-sum-of-tensor-codes.md)) admits a decomposition $x = a + b$ with $a \in C_1 \otimes \mathbb{F}_2^{n_2}$ and $b \in \mathbb{F}_2^{n_1} \otimes C_2$ such that

$$
\rho \left( n_1\, |a|_{\mathrm{col}} + n_2\, |b|_{\mathrm{row}} \right) \le |x| ,
$$

where $|a|_{\mathrm{col}}$ is the number of nonzero columns of $a$ (each a codeword of $C_1$, of length $n_1$), $|b|_{\mathrm{row}}$ the number of nonzero rows of $b$ (each a codeword of $C_2$, of length $n_2$), and $|x|$ the Hamming weight of $x$. Each nonzero column or row is thus weighted by its length.

## Remarks

For $\rho \le 0$ every pair is $\rho$-product-expanding.

The source's claims beyond the statement above. For $n_1 = n_2 = \Delta$ the definition says that $(C_1, C_2)$ is $\rho\Delta$-robust in the sense of Dinur, Hsieh, Lin and Vidick, which is equivalent to $\rho$-agreement testability of the [tensor code](tensor-code.md) $C_1 \otimes C_2$. For all lengths see [Product-expansion is agreement testability of the tensor code](product-expansion-is-agreement-testability.md).

When the pair $(C_1^{\perp}, C_2^{\perp})$ of the [dual codes](../../../InformationTheory/error-correcting-codes/linear-codes/dual.md) is $\rho$-product-expanding as well, $(C_1, C_2)$ is *two-sided* product-expanding with constant $\rho$; see [Two-sided product-expansion of a pair of codes](two-sided-product-expansion-of-a-pair-of-codes.md).

## Sources

- Irit Dinur, Min-Hsiu Hsieh, Ting-Chun Lin, Thomas Vidick, "Good quantum LDPC codes with linear time decoders", STOC (2023); arXiv:2206.07750, Section 2.6, Definitions 2.7-2.9.
- Irit Dinur, Shai Evra, Ron Livne, Alexander Lubotzky, Shahar Mozes, "Locally testable codes with constant rate, distance, and locality", STOC (2022); arXiv:2111.04808, Definition 2.8 and Lemma 2.9.
