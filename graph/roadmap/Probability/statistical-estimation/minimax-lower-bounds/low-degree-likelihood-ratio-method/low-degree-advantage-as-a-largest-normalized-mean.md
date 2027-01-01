# Low-degree advantage as a largest normalized mean

Let $(\mathbb{Q}_n, \mathbb{P}_n)$ be the pairs of distributions of a [testing problem](low-degree-likelihood-ratio.md), let $n$ be an index and $D$ a natural number, and let $V_n^{\le D}$ and $L_n^{\le D}$ be as on that page. Then

$$
\|L_n^{\le D}\| = \max_{f \in V_n^{\le D},\ \mathbb{E}_{\mathbb{Q}_n}[f^2] > 0} \frac{\mathbb{E}_{\mathbb{P}_n}[f]}{\sqrt{\mathbb{E}_{\mathbb{Q}_n}[f^2]}},
$$

and the maximum is attained. So the advantage measures how large the mean under the planted distribution of a polynomial statistic of degree at most $D$ can be, relative to its root mean square under the null distribution.

## Proof sketch

For $f \in V_n^{\le D}$, $\mathbb{E}_{\mathbb{P}_n}[f] = \langle f, L_n \rangle = \langle f, L_n^{\le D} \rangle$, and the Cauchy–Schwarz inequality gives the upper bound. Since $\langle 1, L_n^{\le D} \rangle = \mathbb{E}_{\mathbb{Q}_n}[L_n] = 1$, the function $f = L_n^{\le D}$ is not $0$, and it gives equality. This proof is derived here.

## Sources

- D. Kunisky, A. S. Wein, A. S. Bandeira, "Notes on Computational Hardness of Hypothesis Testing: Predictions Using the Low-Degree Likelihood Ratio", Mathematical Analysis, its Applications and Computation, Springer (2022), arXiv:1907.11636.
- S. B. Hopkins, "Statistical Inference and the Sum of Squares Method", PhD thesis, Cornell University (2018).
