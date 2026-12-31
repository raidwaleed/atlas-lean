# Uniform error of the naive Bayes score under small parameter errors

Take population [naive Bayes parameters](ng-jordan-naive-bayes-parameters.md) for $n\ge1$ binary or bounded continuous inputs and a number $0<p_0\le\tfrac12$ such that $p_0\le\pi_T\le1-p_0$ and either $p_0\le q_{ib}\le1-p_0$ for all $i,b$ (binary inputs) or $\sigma_i^2\ge p_0$ for all $i$ (continuous inputs). Let $0\le\eta\le p_0/2$, and let $\widehat\pi_b$ with $\widehat\pi_T+\widehat\pi_F=1$, together with $\widehat q_{ib}$ or with $\widehat\mu_{ib}\in[0,1]$ and $\widehat\sigma_i^2$, be numbers that differ from the corresponding population parameters by at most $\eta$. Then

- $\widehat\pi_b\ge p_0/2$, and $p_0/2\le\widehat q_{ib}\le1-p_0/2$ or $\widehat\sigma_i^2\ge p_0/2$, so that the [score](ng-jordan-naive-bayes-score.md) $\widehat L$ with these numbers is defined at every point of the input cube;
- for every point $x$ of the cube, with the population score $L_\infty$,

$$
|\widehat L(x)-L_\infty(x)|\le\frac{4n\eta}{p_0^2}.
$$

## Depends on

- [Naive Bayes parameters for binary and bounded continuous inputs](ng-jordan-naive-bayes-parameters.md)
- [Naive Bayes log odds and the strict decision threshold](ng-jordan-naive-bayes-score.md)

## Proof depends on

None.

## Expansion

The statement with its constants and its proof are derived here; no further steps need pages.

## Sources

- A. Y. Ng and M. I. Jordan, [*On Discriminative vs. Generative classifiers: A comparison of logistic regression and naive Bayes*](https://proceedings.neurips.cc/paper_files/paper/2001/file/7b7a53e239400a13bd6be6c91c4f6c4e-Paper.pdf), Advances in Neural Information Processing Systems 14 (2001), PDF pp. 4 and 5, Theorem 4, equation (4) and its proof sketch, for the use of such a bound. The explicit constants and the proof are derived here.
