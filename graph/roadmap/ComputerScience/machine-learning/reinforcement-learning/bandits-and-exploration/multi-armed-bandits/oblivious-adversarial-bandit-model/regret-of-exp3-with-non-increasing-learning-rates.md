# Regret of Exp3 with non-increasing learning rates

Let $k \ge 1$ be a number of arms, $n \ge 0$ a horizon and $x \in [0, 1]^{n \times k}$ the reward table of an
[oblivious adversarial bandit](../oblivious-adversarial-bandits.md). For every non-increasing sequence
$(\eta_t)_{t \ge 1}$ of positive reals, [Exp3 with the learning rates $(\eta_t)$](exp3-with-time-varying-learning-rates.md)
has [regret](../oblivious-adversarial-bandits.md)

$$
R_n \le \frac{k}{2} \sum_{t=1}^{n} \eta_t + \frac{\ln k}{\eta_n}
$$

on $x$, where $\ln$ is the [real logarithm](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md).
For $n = 0$ the sum is empty and $\eta_0$ stands for $\eta_1$.

## Proof sketch

For $n = 0$ the regret is $0$. Let $n \ge 1$. Work with the losses $y_{t,j} = 1 - x_{t,j} \in [0, 1]$; the regret is the expected total loss minus the smallest total
loss of an arm. For a fixed sequence of arms played let $P_t$ be the distribution of round $t$, let $\hat Y_t(j) \ge 0$ be the
loss estimates, let $\hat L_t(j) = \sum_{s \le t} \hat Y_s(j)$, and for $\eta > 0$ put
$\Phi_t(\eta) = -\frac1\eta \ln\bigl(\frac1k \sum_{j=1}^k e^{-\eta \hat L_t(j)}\bigr)$, so that $\Phi_0 = 0$;
here $e^u$ is the
[exponential function](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md).

- By $e^{-u} \le 1 - u + u^2/2$ for $u \ge 0$ ([Taylor's theorem](../../../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md))
  and $\ln u \le u - 1$ for $u > 0$ ([linear lower bound for the exponential](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/add-one-le-exp.md)),

    $$
    \sum_{j=1}^k P_t(j) \hat Y_t(j) \le \frac{\eta_t}{2} \sum_{j=1}^k P_t(j) \hat Y_t(j)^2 + \Phi_t(\eta_t) - \Phi_{t-1}(\eta_t).
    $$

- $\Phi_t$ is non-increasing in $\eta$ by the
  [mean value theorem](../../../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md), because its derivative is $-1/\eta^2$ times a Kullback–Leibler divergence, which
  is [nonnegative](../../../../../../Analysis/special-functions/elementary-transcendental-functions/log-sum-exp-softmax-and-softplus/sum-mul-log-div-nonneg-eq-zero-iff.md).
  As $\eta_{t+1} \le \eta_t$, the sum over $t$ of the differences $\Phi_t(\eta_t) - \Phi_{t-1}(\eta_t)$ is at most
  $\Phi_n(\eta_n)$, and $\Phi_n(\eta_n) \le \hat L_n(i) + \frac{\ln k}{\eta_n}$ for every arm $i$.
- Take expectations under the [action law](action-law.md). The left side of the first display is the loss of the arm
  played in round $t$. The estimates are
  [unbiased](../../../../online-learning-and-boosting/prediction-with-expert-advice/regret-in-the-experts-setting/sum-mul-importance-estimate.md),
  so the expectation of $\hat L_n(i)$ is $\sum_{t=1}^n y_{t,i}$, and the expectation of
  $\sum_{j=1}^k P_t(j) \hat Y_t(j)^2$ is $\sum_{j=1}^k y_{t,j}^2 \le k$.

## Remarks

For $k \ge 2$ the rates $\eta_t = \sqrt{\ln k / (t k)}$, which do not depend on the horizon,
give $R_n \le 2 \sqrt{n k \ln k}$; see
[Regret of Exp3 with the learning rates $\sqrt{\ln k/(tk)}$](regret-of-exp3-with-horizon-free-learning-rates.md).

For $k \ge 2$ and $n \ge 1$ the constant rate $\eta_t = \sqrt{2 \ln k / (n k)}$ gives the bound $\sqrt{2 n k \ln k}$ of
[Regret of Exp3 for adversarial bandits](../regret-of-exp3-for-adversarial-bandits.md).

The source's claims beyond the statement above. The source allows the adversary to adapt its losses to the past plays; the statement takes a reward table fixed before
play, a special case.

## Sources

- S. Bubeck and N. Cesa-Bianchi, *Regret Analysis of Stochastic and Nonstochastic Multi-armed Bandit Problems*, Foundations and Trends in Machine Learning 5(1) (2012), 1–122, doi:10.1561/2200000024; the version read is arXiv:1204.5721v2, whose page numbers are those of the journal version, Section 3.1, Theorem 3.1, bounds (3.3) and (3.2), p. 24, and its proof, pp. 24–27, which shows the bound (3.4) for every non-increasing sequence of parameters; the proof uses $\ln x \le x - 1$, $e^{-x} - 1 + x \le x^2/2$ for $x \ge 0$, the unbiasedness of the loss estimates, the nonnegativity of the Kullback–Leibler divergence and $\sum_{t=1}^{n} 1/\sqrt{t} \le 2\sqrt{n}$. The adversarial bandit problem takes $k \ge 2$ arms (Chapter 1, p. 6); the same protocol mentions a horizon $n \ge k$ that the forecaster may know, which the proof of (3.4) does not use, and the statement takes every $n \ge 0$.
