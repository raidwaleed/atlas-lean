# Product-expansion is agreement testability of the tensor code

Let $C_1 \subseteq \mathbb{F}_2^{n_1}$ and $C_2 \subseteq \mathbb{F}_2^{n_2}$ be binary linear codes, with lengths $n_1, n_2 \ge 0$, and let $\rho$ be a real number. The pair $(C_1, C_2)$ is [$\rho$-product-expanding](product-expansion-of-a-pair-of-codes.md) if and only if the [tensor code](tensor-code.md) $C_1 \otimes C_2$ is [$\rho$-agreement testable](../../../InformationTheory/error-correcting-codes/local-testing-and-decoding/left-right-cayley-complex-codes/agreement-testability-tensor.md), that is, if and only if for every $n_1 \times n_2$ matrix $c$ whose columns lie in $C_1$ and every $n_1 \times n_2$ matrix $r$ whose rows lie in $C_2$ there is $w \in C_1 \otimes C_2$ with

$$
\rho \left( \frac{\#\{j : c_{\cdot j} \ne w_{\cdot j}\}}{n_2} + \frac{\#\{i : r_{i \cdot} \ne w_{i \cdot}\}}{n_1} \right) \le \frac{|c - r|}{n_1 n_2},
$$

where $|\cdot|$ is the Hamming weight, $c_{\cdot j}$ is the column $j$ of $c$ and $r_{i \cdot}$ the row $i$ of $r$. If $n_1 = 0$ or $n_2 = 0$, a division by $0$ is read as $0$.

## Proof sketch

Let $n_1, n_2 \ge 1$. Multiplied by $n_1 n_2$, the inequality reads $\rho(n_1 k + n_2 l) \le |c - r|$, where $k$ is the number of columns in which $c$ and $w$ differ and $l$ the number of rows in which $r$ and $w$ differ.

For $c$ and $r$ as above the word $x = c - r$ lies in $C_1 \boxplus C_2$, and every word of $C_1 \boxplus C_2$ has this form. If $x = a + b$, where the columns of $a$ lie in $C_1$ and the rows of $b$ lie in $C_2$, then $w = c - a = r + b$ has its columns in $C_1$ and its rows in $C_2$, so $w \in C_1 \otimes C_2$. Conversely, each $w \in C_1 \otimes C_2$ gives the decomposition $x = (c - w) + (w - r)$ of this kind. The nonzero columns of $a = c - w$ are those in which $c$ and $w$ differ, and the nonzero rows of $b = w - r$ are those in which $r$ and $w$ differ. So the two inequalities are the same.

If $n_1 = 0$ or $n_2 = 0$, the only matrix is the empty one, and both conditions hold for every $\rho$.

## Sources

- Irit Dinur, Min-Hsiu Hsieh, Ting-Chun Lin, Thomas Vidick, "Good quantum LDPC codes with linear time decoders", STOC (2023); arXiv:2206.07750, Section 2.6, Definitions 2.7-2.9, for codes of equal length (not read; unverified); the equivalence for all lengths is derived here.
- Irit Dinur, Shai Evra, Ron Livne, Alexander Lubotzky, Shahar Mozes, "Locally testable codes with constant rate, distance, and locality", STOC (2022); arXiv:2111.04808, Definition 2.8 and Lemma 2.9 (not read; unverified).
