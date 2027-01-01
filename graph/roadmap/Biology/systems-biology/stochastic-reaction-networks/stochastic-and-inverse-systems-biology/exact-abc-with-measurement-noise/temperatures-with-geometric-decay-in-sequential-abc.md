# Temperatures with geometric decay in sequential ABC

Let $\alpha \in (0, 1)$, let $S_0, S_1, \dots$ be real numbers, and let $T_0, T_1, \dots$ be real numbers with

$$T_{t+1} = \max\{1,\ \min\{S_t,\ \alpha T_t\}\} \qquad \text{for every } t \ge 0 .$$

**Theorem.** There is a $t \ge 0$ such that $T_s = 1$ for every $s \ge t$.

## Remarks

The source's claims beyond the statement above (not read; unverified). In the scheme of [Tempered, importance-weighted acceptance in sequential ABC](tempered-importance-weighted-acceptance-in-sequential-abc.md), $S_t$ is a temperature at which an estimate of the acceptance rate matches a target, when there is one. Derived here: the choice $S_t = \alpha T_t$ gives $T_{t+1} = \max\{1, \alpha T_t\}$.

The maximum with $1$ matters: for $T_{t+1} = \alpha T_t$ alone one has $T_t = \alpha^t T_0 \to 0$. This is not part of the formal statement.

## Proof sketch

Derived here. Let $M = \max\{1, T_0\}$. By induction, $T_t \le \max\{1, \alpha^t M\}$ for every $t \ge 0$: it holds for $t = 0$, and $\alpha T_t \le \max\{\alpha, \alpha^{t+1} M\}$ gives the step. For $t \ge 1$ also $T_t \ge 1$. So $T_t = 1$ when $t \ge 1$ and $\alpha^t M \le 1$, which holds for all large $t$.

## Sources

- Y. Schälte, J. Hasenauer, "Efficient exact inference for dynamical systems with noisy measurements using sequential approximate Bayesian computation", Bioinformatics 36 (Suppl. 1) (2020), i551–i559, Section 2.7 (temperature schemes), <https://doi.org/10.1093/bioinformatics/btaa397> (PMC7355286) (not read; unverified).
