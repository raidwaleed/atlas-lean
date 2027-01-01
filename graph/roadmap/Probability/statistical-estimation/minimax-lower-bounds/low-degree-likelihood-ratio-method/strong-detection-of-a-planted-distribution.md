# Strong detection of a planted distribution

For each natural number $n$ let $N_n$ be a natural number, and let $\mathbb{Q}_n$ (null) and $\mathbb{P}_n$ (planted) be probability distributions on $\mathbb{R}^{N_n}$. A *test* is a sequence of measurable sets $R_n \subseteq \mathbb{R}^{N_n}$: it rejects the samples in $R_n$ and accepts the others.

**Strong detection** holds for the pairs $(\mathbb{Q}_n, \mathbb{P}_n)$ when there is a test with

$$
\mathbb{Q}_n(\text{reject}) + \mathbb{P}_n(\text{accept}) = \mathbb{Q}_n(R_n) + \mathbb{P}_n(\mathbb{R}^{N_n} \setminus R_n) \to 0 \qquad (n \to \infty).
$$

The pairs of distributions of a [testing problem](low-degree-likelihood-ratio.md) are an example. The definition does not ask that $\mathbb{P}_n$ be absolutely continuous with respect to $\mathbb{Q}_n$.

## Sources

- D. Kunisky, A. S. Wein, A. S. Bandeira, "Notes on Computational Hardness of Hypothesis Testing: Predictions Using the Low-Degree Likelihood Ratio", Mathematical Analysis, its Applications and Computation, Springer (2022), arXiv:1907.11636.
- S. B. Hopkins, "Statistical Inference and the Sum of Squares Method", PhD thesis, Cornell University (2018).
