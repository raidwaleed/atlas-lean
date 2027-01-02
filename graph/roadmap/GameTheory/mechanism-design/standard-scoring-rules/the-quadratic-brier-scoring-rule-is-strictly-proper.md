# The quadratic (Brier) scoring rule is strictly proper

Let $\Omega$ be a finite set of outcomes. A report is a point $p$ of the probability simplex, that is, a function $p : \Omega \to [0, 1]$ with $\sum_{\omega} p(\omega) = 1$. The quadratic [scoring rule](../proper-scoring-rules-quadratic-logarithmic-and-l/scoring-rule.md) pays $S(p, \omega) = 2 p(\omega) - \sum_{\omega'} p(\omega')^2$ when the outcome $\omega$ occurs, and the Brier score is $-\sum_{\omega'} (p(\omega') - \mathbf 1[\omega' = \omega])^2$.

1. Both are [strictly proper](../proper-scoring-rules-quadratic-logarithmic-and-l/is-strictly-proper.md) on the whole probability simplex: for every belief $q$ in the simplex, the expected score $\sum_\omega q(\omega) S(p, \omega)$ over the reports $p$ is largest at $p = q$ and only there, and likewise for the Brier score.
2. The quadratic scores lie in $[-1, 1]$. If $\Omega$ has at least two elements, then for each outcome $\omega$ the scores $S(p, \omega)$ of the reports $p$ fill the whole interval $[-1, 1]$.
3. For real $a$ and $b > 0$, the positive affine transformation $a + bS$ is strictly proper, and its scores lie in $[a - b, a + b]$. If $\Omega$ has at least two elements, then for each outcome $\omega$ the scores $a + b S(p, \omega)$ of the reports $p$ fill the whole interval $[a - b, a + b]$.

See [Characterization of strictly proper real-valued scoring rules](../proper-scoring-rules/is-strictly-proper-iff-exists-strict-con.md).

## Proof sketch

The expected score $\sum_\omega q(\omega) S(p, \omega)$ under belief $q$ of report $p$ is $\|q\|^2 - \|p - q\|^2$, where $\|\cdot\|$ is the Euclidean norm, and this is uniquely maximized at $p = q$. The Brier score is $S - 1$. Adding a constant and multiplying by $b > 0$ keep the maximizer.

Since $0 \le p(\omega') \le 1$, we have $\sum_{\omega'} p(\omega')^2 \le \sum_{\omega'} p(\omega') = 1$, so $S(p, \omega) \ge -1$. Also $S(p, \omega) \le 2 p(\omega) - p(\omega)^2 \le 1$. If $\omega' \ne \omega$ is a second outcome, the report with $p(\omega) = t$ and $p(\omega') = 1 - t$ has the score $S(p, \omega) = 1 - 2(1 - t)^2$, which runs continuously from $-1$ to $1$ as $t$ runs from $0$ to $1$. The map $s \mapsto a + bs$ carries $[-1, 1]$ onto $[a - b, a + b]$.

## Sources

- Eric Friedman, Paul Resnick and Rahul Sami, "Manipulation-Resistant Reputation Systems", Algorithmic Game Theory, Cambridge University Press, 2007.
- Glenn W. Brier, "Verification of Forecasts Expressed in Terms of Probability", Monthly Weather Review, 1950.
- Tilmann Gneiting and Adrian E. Raftery, "Strictly Proper Scoring Rules, Prediction, and Estimation", Journal of the American Statistical Association, 2007.
