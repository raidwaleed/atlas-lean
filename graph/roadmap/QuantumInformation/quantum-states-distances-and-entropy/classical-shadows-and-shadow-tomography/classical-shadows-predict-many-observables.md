# Huang-Kueng-Preskill: classical shadows predict many properties from few measurements

Let $O_1, \dots, O_M$ be $M \ge 1$ observables on $n$ qubits, $\varepsilon, \delta \in (0,1)$, and

$$
V = \max_{i} \left\| O_i - \tfrac{\mathrm{Tr}(O_i)}{2^n} I \right\|^2_{\mathrm{shadow}}, \qquad
N = O\!\left( \log(2M/\delta) \left( 1 + \frac{V}{\varepsilon^2} \right) \right).
$$

Take $N$ independent classical shadow snapshots of $\rho$, split into $K = \lceil \tfrac{32}{9} \log(2M/\delta) \rceil$ batches of $\max\{1, \lceil 8V/\varepsilon^2 \rceil\}$ snapshots each, with $\log$ the natural logarithm. If the observables are chosen independently of the snapshots, the median-of-means estimators $\hat o_i$ satisfy $|\hat o_i - \mathrm{Tr}(O_i\rho)| \le \varepsilon$ for all $i \le M$ simultaneously with probability at least $1 - \delta$. The same holds with more or larger batches, so the observables may be specified after the measurements are performed, provided that their choice does not depend on the snapshots and that the batches suffice for them. For $V \ge \varepsilon^2$ the number of snapshots is $O(\log(2M/\delta)\, V/\varepsilon^2)$. The expectation of a multiple of the identity is known without any snapshot.

## Proof sketch

Average within each of the $K$ batches and take medians. Chebyshev's inequality with the shadow-norm variance bound makes each batch mean $\varepsilon$-accurate with probability at least $7/8$ when each batch has at least $8V/\varepsilon^2$ snapshots, median-of-means amplification brings the failure probability for one observable to at most $e^{-9K/32} \le \delta/(2M)$, and a union bound covers all observables. The union bound needs a list of observables that does not depend on the snapshots.

## Depends on

- [Classical shadows from randomized measurements](randomized-measurement-classical-shadow.md)
- [The shadow norm of an observable](shadow-norm-of-an-observable.md)
- [Univariate median-of-means estimator](../../../ComputerScience/machine-learning/distribution-shift-and-robustness/heavy-tailed-robust-estimation/univariate-median-of-means-estimator.md)

## Proof depends on

- [Variance bound for single-snapshot estimators](variance-of-classical-shadow-estimators.md)
- [Median amplification](../../../Probability/concentration-inequalities/median-of-means-amplification/measure-real-sample-median-not-mem-icc-l.md)

## Sources

- Hsin-Yuan Huang, Richard Kueng, John Preskill, "Predicting many properties of a quantum system from very few measurements", Nature Physics 16 (2020); arXiv:2002.08953v2, Theorem 1 with equations (S13) and (S14), p. 13. The theorem has explicit constants: $2\log(2M/\delta)$ batches, each of $34/\varepsilon^2$ times the maximum $V$ in the display above. The statement above has the constants of the linked median amplification instead, and batches of at least one snapshot; equation (S15), p. 13, gives the order of the number of snapshots without the dependence on $\delta$. That the observables may be specified after the measurements is from the abstract, p. 1, and from p. 33; the condition that their choice does not depend on the snapshots is added here.
