# Log-determinant bound by the effective dimension

Let $N \ge 1$ and $T \ge 0$ be integers, let $\Lambda = \operatorname{diag}(\lambda_1, \dots, \lambda_N)$ with
$0 < \lambda_1 \le \dots \le \lambda_N$ and $\lambda = \lambda_1$, and let $d$ be the
[effective dimension](effective-dimension.md) of $\lambda_1, \dots, \lambda_N$ for the horizon $T$, that is, the
largest $d \in \{1, \dots, N\}$ with $(d - 1)\,\lambda_d \le T / \log(1 + T/\lambda)$. For $T = 0$ the quotient is
read as $0$, so that $d = 1$. For vectors
$x_1, \dots, x_T \in \mathbb{R}^N$ with $\lVert x_t \rVert_2 \le 1$ for every $t$, the
[Gram matrix](elliptical-gram.md) $V_T = \Lambda + \sum_{t=1}^T x_t x_t^{\mathsf T}$ satisfies

$$
\log \frac{\det V_T}{\det \Lambda} \le 2d \log\Big(1 + \frac{T}{\lambda}\Big),
$$

where $\log$ is the [real logarithm](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md).

## Proof sketch

The proof uses [Hadamard's inequality](../../../../../../LinearAlgebra/positive-definite-matrices/determinant-inequalities/hadamard-s-inequality-and-determinant-bounds-for/det-le-prod-diag.md) for $V_T$, and the [linear lower bound for the exponential](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/add-one-le-exp.md) in the form $\log u \le u - 1$ for $u > 0$.

## Sources

- M. Valko, R. Munos, B. Kveton and T. Kocák, "Spectral bandits for smooth graph functions", in *Proceedings of the 31st International Conference on Machine Learning (ICML 2014)*, PMLR 32, 2014; the version read is hal-00986818v3, with the supplementary material, whose PDF pages are used here, <https://inria.hal.science/hal-00986818v3>: Section 4, the assumption on $\Lambda$ and the vectors (p. 4), Lemmas 4, 5 and 6 (p. 6), and their proofs (pp. 11–12).
