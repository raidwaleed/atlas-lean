# Agreement testability and robustness of tensor codes

Let $C_1 \subseteq \mathbb{F}_2^{n_1}$ and $C_2 \subseteq \mathbb{F}_2^{n_2}$ be linear codes of lengths $n_1,n_2\ge 1$, and view words of length $n_1 n_2$ as $n_1 \times n_2$ matrices, so that $C_1 \otimes C_2$ consists of the matrices whose columns lie in $C_1$ and whose rows lie in $C_2$. The tensor code $C_1 \otimes C_2$ is **$\kappa$-agreement testable** if for every matrix $c$ whose columns lie in $C_1$ and every matrix $r$ whose rows lie in $C_2$ there is $w \in C_1 \otimes C_2$ with

$$
\kappa \left( \frac{\#\{j : c_{\cdot j} \ne w_{\cdot j}\}}{n_2} + \frac{\#\{i : r_{i \cdot} \ne w_{i \cdot}\}}{n_1} \right) \le \frac{|c - r|}{n_1 n_2},
$$

where $|\cdot|$ is Hamming weight. The sum in brackets on the left side adds the fraction of the columns of $c$ and the fraction of the rows of $r$ that must be changed to obtain $w$; multiplied by $n_1 n_2$ it weights each changed column by its length $n_1$ and each changed row by its length $n_2$. The tensor code is **$\tau$-robustly testable** if for every $f \in \mathbb{F}_2^{n_1 \times n_2}$,

$$
\tfrac12 \bigl( \mathrm{dist}(f, C_1 \otimes \mathbb{F}_2^{n_2}) + \mathrm{dist}(f, \mathbb{F}_2^{n_1} \otimes C_2) \bigr) \ge \tau \cdot \mathrm{dist}(f, C_1 \otimes C_2)
$$

in relative Hamming distance.

For $\delta_1,\delta_2>0$, say that the relative distances of $C_1$ and $C_2$ are at least $\delta_1$ and $\delta_2$ if every nonzero word of $C_i$ has Hamming weight at least $\delta_i n_i$; for a nonzero code this says that its [minimum distance](../locally-testable-codes/distance.md) is at least $\delta_i n_i$. For these codes the two notions are equivalent up to the constants:

- for all $\delta_1,\delta_2,\tau>0$ there is $\kappa>0$ such that for all lengths and all such codes, if $C_1\otimes C_2$ is $\tau$-robustly testable, then it is $\kappa$-agreement testable;
- for all $\delta_1,\delta_2,\kappa>0$ there is $\tau>0$ such that for all lengths and all such codes, if $C_1\otimes C_2$ is $\kappa$-agreement testable, then it is $\tau$-robustly testable.

The pair $(C_1,C_2)$ is **two-sided robust** with constant $\kappa$ if both $C_1\otimes C_2$ and the tensor product of the duals $C_1^{\perp} \otimes C_2^{\perp}$ are $\kappa$-agreement testable.

## Sources

- E. Ben-Sasson, M. Sudan, "Robust locally testable codes and products of codes", Random Structures & Algorithms 28 (2006) 387-402 (not read; unverified).
- I. Dinur, S. Evra, R. Livne, A. Lubotzky, S. Mozes, "Locally testable codes with constant rate, distance, and locality", STOC (2022), arXiv:2111.04808, Definitions 2.5 and 2.8 and Lemma 2.9 (not read; unverified).
- I. Dinur, M.-H. Hsieh, T.-C. Lin, T. Vidick, "Good quantum LDPC codes with linear time decoders", STOC (2023), arXiv:2206.07750, Section 2.6 (not read; unverified).
