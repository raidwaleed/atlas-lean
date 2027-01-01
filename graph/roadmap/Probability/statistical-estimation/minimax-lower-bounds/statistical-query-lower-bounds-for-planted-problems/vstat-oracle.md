# VSTAT oracle

Let $D$ be a probability measure on a measurable space $\mathcal{X}$, let $t > 0$ be a real number, and let $h : \mathcal{X} \to [0,1]$ be a measurable query, with $p = \int h \, dD$. The oracle **VSTAT($t$)** may answer $h$ with any real number $v$ such that

$$
|v - p| \le \max\Bigl\{\frac{1}{t},\, \sqrt{\frac{p(1-p)}{t}}\Bigr\}.
$$

The answer $v$ need not lie in $[0,1]$.

See [Relations between STAT and VSTAT oracles and their simulation from samples](stat-vstat-relations-and-simulation.md) for the oracle STAT, and [Statistical dimension with average correlation](vstat-oracle-statistical-dimension.md) for the statistical dimension.

## Remarks

If $t$ is a positive integer, then the standard deviation of the average of $h$ over $t$ independent samples from $D$ is at most $\sqrt{p(1-p)/t}$, with equality when $h$ takes only the values $0$ and $1$. In this sense the oracle mimics the accuracy of an empirical average over $t$ samples. This is not part of the definition.

## Sources

- V. Feldman, E. Grigorescu, L. Reyzin, S. Vempala, Y. Xiao, "Statistical Algorithms and a Lower Bound for Detecting Planted Cliques", Journal of the ACM 64 (2017), arXiv:1201.1214.
