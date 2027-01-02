# Replicable bounded-mean and coin-bias estimation

Let $X$ be a measurable space, $\varphi : X \to [0, 1]$ a measurable function, and $\tau, \delta, \rho$ real numbers with $\tau > 0$, $\delta > 0$ and $2\delta < \rho \le 1$. The algorithm rSTAT sets $\alpha=2\tau/(\rho+1-2\delta)$ and draws a shared offset $s$ uniformly from $[0,\alpha]$. It cuts $[0,1]$ at the points $s+j\alpha$ in $(0,1]$, for integers $j\ge0$. The intervals include their left endpoints, and the last one also includes $1$; if $1$ is itself a cut point, the last interval is the single point $1$. Including $1$ in the last interval makes the rule defined even when the empirical mean equals $1$. The algorithm returns the midpoint of the interval containing the empirical mean of $\varphi$ on its sample.

Let the sample size $m$ be an integer with

$$
m \ge \frac{2\log(2/\delta)}{\tau^2(\rho - 2\delta)^2} .
$$

Then for every probability distribution $D$ on $X$, on samples of $m$ points drawn i.i.d. from $D$:

- two runs with the same offset on two independent samples return different values with probability at most $\rho$, so rSTAT is strongly $\rho$-[replicable](replicable-algorithms-with-shared-seed.md);
- the returned value lies within $\tau$ of $\mathbb{E}_{x \sim D}\varphi(x)$ except with probability at most $\delta$, so rSTAT is a $(\tau, \delta)$-estimator of the mean of $\varphi$.

In particular, with $X = \{\text{true}, \text{false}\}$ and $\varphi$ the indicator of $\text{true}$, it estimates the bias $\Pr_D[\text{true}]$ of a coin $D$.

## Remarks

The source's claims beyond the statement above. Equivalently for both probability guarantees, one may omit a cut exactly at $1$ and include $1$ in the preceding interval. Derived here: since $\alpha>0$, only finitely many offsets $s\in[0,\alpha]$ satisfy $s+j\alpha=1$ for an integer $j\ge0$, so the two rules agree almost surely.

## Proof sketch

By [Hoeffding's inequality](../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-abs-avg-sub-ge-le.md), each empirical mean is within $\tau' = \tau(\rho - 2\delta)/(\rho + 1 - 2\delta)$ of the mean except with probability at most $\delta$, and the midpoint moves the estimate by at most $\alpha/2$, for a total error at most $\tau' + \alpha/2 = \tau$. Two runs with the same offset return different values only if a cut point separates their empirical means, which has probability at most $2\tau'/\alpha = \rho - 2\delta$ over the offset when both means are accurate; adding the $2\delta$ failure probability gives $\rho$ (proof of Theorem 2.3).

The proof uses [Randomized-threshold and random-grid rounding lemmas](randomized-rounding-disagreement.md).

## Sources

- R. Impagliazzo, R. Lei, T. Pitassi and J. Sorrell, "Reproducibility in Learning", Proceedings of the 54th Annual ACM SIGACT Symposium on Theory of Computing (STOC), 2022, Section 2, Algorithm 1 and Theorem 2.3; open copy: <https://arxiv.org/abs/2201.08430>.
- W. Hoeffding, "Probability Inequalities for Sums of Bounded Random Variables", Journal of the American Statistical Association, 1963.
