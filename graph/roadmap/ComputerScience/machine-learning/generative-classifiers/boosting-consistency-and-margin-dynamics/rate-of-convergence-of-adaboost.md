# Rate of convergence of AdaBoost's exponential loss

Without any weak-learning assumption, AdaBoost's empirical exponential loss comes within $\varepsilon$ of any comparator of $\ell^1$-norm $B$ after polynomially many rounds in $B$ and $1/\varepsilon$.

**Theorem (Mukherjee–Rudin–Schapire).** Consider AdaBoost on a finite training set of $m$ examples, on which the base class gives finitely many sign patterns, the columns of $M_{ij}=y_ih_j(x_i)\in\{-1,1\}$. Assume that no column of $M$ or of $-M$ is identically $1$ (no perfect base classifier). At each round the weak learner returns a column of largest absolute weighted edge and the step minimizes the loss exactly along it. Let $\hat L(\lambda)=\frac1m\sum_i\exp(-(M\lambda)_i)$ be the empirical exponential loss of a combination $\lambda$. Then:

1. for every comparator $\lambda^*$ with $\|\lambda^*\|_1\le B$ and every $\varepsilon>0$, AdaBoost's iterate satisfies $\hat L(\lambda_t)\le\hat L(\lambda^*)+\varepsilon$ after at most $t=O(1+B^6/\varepsilon^5)$ rounds;
2. there is a data-dependent constant $C$ such that $\hat L(\lambda_t)\le\inf_\lambda\hat L(\lambda)+\varepsilon$ after at most $C/\varepsilon$ rounds, even when the infimum is not attained;
3. the dependence on $B$ cannot be removed: there is a family of training sets with comparators of norm $B\to\infty$ along which the number of rounds needed to come within $\varepsilon$ of the comparator grows polynomially in $B$. This compares different training sets; it says nothing about one fixed training set at a fixed $\varepsilon$.

## Expansion

Relate the per-round decrease of $\hat L$ to the edge of the chosen base classifier, and lower bound the edge in terms of the current suboptimality relative to $\lambda^*$ and $\|\lambda^*\|_1$. Solve the resulting recurrence to get the polynomial rate. For the $C/\varepsilon$ rate, decompose the training set into a part where the loss can be driven to zero and a part where a finite minimizer exists, and analyze both. The lower bound is an explicit family of small examples.

## Depends on

- [One AdaBoost round multiplies the exponential loss by $2\sqrt{\varepsilon_T(1-\varepsilon_T)}$](../../online-learning-and-boosting/adaboost/exp-loss-score-succ.md)

## Proof depends on

- [One AdaBoost round multiplies the exponential loss by $2\sqrt{\varepsilon_T(1-\varepsilon_T)}$](../../online-learning-and-boosting/adaboost/exp-loss-score-succ.md)

## Sources

- I. Mukherjee, C. Rudin and R. E. Schapire, *The rate of convergence of AdaBoost*, Journal of Machine Learning Research 14 (2013), main theorems. [https://jmlr.org/papers/v14/mukherjee13b.html](https://jmlr.org/papers/v14/mukherjee13b.html)
