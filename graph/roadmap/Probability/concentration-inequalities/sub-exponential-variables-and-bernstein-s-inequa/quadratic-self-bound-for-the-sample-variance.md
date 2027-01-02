# A quadratic self-bound for the sample variance

Let $n\ge 2$ be an integer and $x_1,\ldots,x_n\in[0,1]$. Write $\bar x$ for their
arithmetic mean and $\bar x_{-i}$ for the mean of the $n-1$ entries other than $x_i$.
Let $F$ be $n$ times the divide-by-$n$ sample variance and $F_i$ the sum of squared
deviations after deleting entry $i$ and recomputing the mean. Thus

$$
F=\sum_{j=1}^n (x_j-\bar x)^2,\qquad
F_i=\sum_{j\ne i}(x_j-\bar x_{-i})^2,\qquad D_i=F-F_i.
$$

The decreases on deletion satisfy

$$
0\le D_i\le 1\quad(1\le i\le n),\qquad
\sum_{i=1}^n D_i^2\le F.
$$

## Sources

This result is derived here. The citation below identifies the empirical Bernstein bound and its conventions.

- Z. Zhang, Y. Chen, J. D. Lee and S. S. Du, "Settling the Sample Complexity of Online Reinforcement Learning", arXiv:2307.13586v4, the version read: Appendix A, Lemma 19 (p. 23), stated there after Theorem 4 of A. Maurer and M. Pontil, "Empirical Bernstein bounds and sample variance penalization", COLT 2009. [arXiv](https://arxiv.org/abs/2307.13586v4)
