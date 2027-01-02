# Regret of Exp3 with the learning rates $\sqrt{\ln k/(tk)}$

Let $k \ge 2$ be a number of arms, $n \ge 0$ a horizon and $x \in [0, 1]^{n \times k}$ the reward table of an
[oblivious adversarial bandit](../oblivious-adversarial-bandits.md).
[Exp3 with the learning rates](exp3-with-time-varying-learning-rates.md) $\eta_t = \sqrt{\ln k / (t k)}$, $t \ge 1$,
which do not depend on the horizon, has [regret](../oblivious-adversarial-bandits.md)

$$
R_n \le 2 \sqrt{n k \ln k}
$$

on $x$, where $\ln$ is the [real logarithm](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md) and
$\sqrt{\cdot}$ the [real square root](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md).

## Proof sketch

For $n = 0$ both sides are $0$. Let $n \ge 1$. The rates are positive and non-increasing, so
[the bound for non-increasing learning rates](regret-of-exp3-with-non-increasing-learning-rates.md) applies. By
$\sum_{t=1}^n 1/\sqrt t \le 2 \sqrt n$ (see
[Partial sums of inverse square roots](../../../../online-learning-and-boosting/anytime-online-gradient-descent/ogd-inv-sqrt-sum-le.md)),
its first term is at most $\frac k2 \cdot \sqrt{\ln k / k} \cdot 2 \sqrt n = \sqrt{n k \ln k}$, and its second term is
$\ln k / \eta_n = \sqrt{n k \ln k}$.

## Sources

- S. Bubeck and N. Cesa-Bianchi, *Regret Analysis of Stochastic and Nonstochastic Multi-armed Bandit Problems*, Foundations and Trends in Machine Learning 5(1) (2012), 1–122, doi:10.1561/2200000024; the version read is arXiv:1204.5721v2, whose page numbers are those of the journal version, Section 3.1, Theorem 3.1, p. 24, and its proof, pp. 24–27.
