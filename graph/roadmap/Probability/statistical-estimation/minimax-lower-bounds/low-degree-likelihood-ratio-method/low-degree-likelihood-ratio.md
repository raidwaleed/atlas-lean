# Low-degree likelihood ratio and low-degree advantage

A **testing problem** is a sequence, indexed by natural numbers $n$, of pairs of probability distributions $(\mathbb{Q}_n, \mathbb{P}_n)$ on $\mathbb{R}^{N_n}$ (null and planted), with $\mathbb{P}_n \ll \mathbb{Q}_n$ and likelihood ratio $L_n = d\mathbb{P}_n/d\mathbb{Q}_n \in L^2(\mathbb{Q}_n)$. For a natural number $D$ let $V_n^{\le D}$ be the set of polynomials of degree at most $D$ in the coordinates of $Y \in \mathbb{R}^{N_n}$ that are square-integrable under $\mathbb{Q}_n$, identified when they agree $\mathbb{Q}_n$-almost everywhere; it is a finite-dimensional subspace of $L^2(\mathbb{Q}_n)$, with inner product $\langle f, g\rangle = \mathbb{E}_{\mathbb{Q}_n}[fg]$ (Kunisky, Wein and Bandeira, Definition 1.14). The **low-degree likelihood ratio** $L_n^{\le D}$ is the orthogonal projection of $L_n$ onto $V_n^{\le D}$, and the **degree-$D$ advantage** is $\|L_n^{\le D}\| = \sqrt{\mathbb{E}_{\mathbb{Q}_n}[(L_n^{\le D})^2]}$.

## Remarks

The space $V_n^{\le D}$ need not contain every polynomial of degree at most $D$: if $\mathbb{Q}_n$ has Cauchy coordinates, $f(Y) = Y_1$ is not in it when $D \ge 1$ and $N_n \ge 1$. This is not part of the formal statement.

For the advantage as a largest normalized mean, see [Low-degree advantage as a largest normalized mean](low-degree-advantage-as-a-largest-normalized-mean.md). For the two notions of detection in a testing problem, see [Strong detection of a planted distribution](strong-detection-of-a-planted-distribution.md) and [Weak detection of a planted distribution](weak-detection-of-a-planted-distribution.md).

## Sources

- D. Kunisky, A. S. Wein, A. S. Bandeira, "Notes on Computational Hardness of Hypothesis Testing: Predictions Using the Low-Degree Likelihood Ratio", Mathematical Analysis, its Applications and Computation, Springer (2022), arXiv:1907.11636.
- S. B. Hopkins, "Statistical Inference and the Sum of Squares Method", PhD thesis, Cornell University (2018).
