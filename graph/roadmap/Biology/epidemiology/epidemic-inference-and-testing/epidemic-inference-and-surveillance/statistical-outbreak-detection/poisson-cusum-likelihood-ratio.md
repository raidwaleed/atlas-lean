# Poisson CUSUM with a likelihood-ratio reference value

Let $0 < \mu_0 < \mu_1$ be the means of a Poisson count in control and out of control, respectively, and put

$$a = \log\frac{\mu_1}{\mu_0}, \qquad k = \frac{\mu_1 - \mu_0}{\log \mu_1 - \log \mu_0}.$$

Let $y_1, y_2, \dots$ be nonnegative integers, the counts monitored over time, and let $h$ and $\gamma$ be real numbers. The [count CUSUM](../../../../../Probability/hypothesis-testing/sequential-tests-and-quickest-change-detection/count-cusum.md) with reference value $k$ and the [EWMA statistic](../../../../../Probability/hypothesis-testing/sequential-tests-and-quickest-change-detection/ewma.md) with forgetting factor $\gamma$ are given by $C_0 = 0$, $z_0 = 0$ and

$$C_i = \max\big(0,\ C_{i-1} + y_i - k\big), \qquad z_i = \gamma y_i + (1 - \gamma) z_{i-1}, \qquad i \ge 1.$$

The alarm time of $C$ above $h$ is the first $i \ge 1$ with $C_i > h$, and $\infty$ when there is none; the alarm time of $z$ above $h$ is defined in the same way.

Write $P_\mu$ for the Poisson law with mean $\mu$ and $f(m; \mu) = e^{-\mu} \mu^m / m!$ for its probability of $m$. Then:

1. $a > 0$ and $\mu_0 < k < \mu_1$.
2. For every integer $m \ge 0$,

    $$\log\frac{f(m; \mu_1)}{f(m; \mu_0)} = m a - (\mu_1 - \mu_0).$$

3. $P_{\mu_0}$ and $P_{\mu_1}$ are mutually absolutely continuous, and $\log \frac{dP_{\mu_1}}{dP_{\mu_0}}(m)$ is the logarithm in 2 for every integer $m \ge 0$.
4. Let $W$ be [Page's CUSUM statistic](../../../../../Probability/hypothesis-testing/sequential-tests-and-quickest-change-detection/page-cusum.md) of the same counts for the law $P_{\mu_0}$ before and $P_{\mu_1}$ after the change: $W_0 = 0$ and $W_i = \max\big(W_{i-1} + \log \frac{dP_{\mu_1}}{dP_{\mu_0}}(y_i),\ 0\big)$ for $i \ge 1$. Then $W_i = a C_i$ for every $i \ge 0$.
5. The first $i \ge 1$ with $W_i > a h$ is the alarm time of $C$ above $h$; both are $\infty$ when there is no such $i$.
6. For every $n \ge 0$, with $0^0 = 1$,

    $$z_n = \sum_{i=1}^{n} \gamma (1 - \gamma)^{n-i} y_i.$$

## Remarks

- In use, $h > 0$ is the decision threshold and $0 < \gamma \le 1$.
- The number $k$ is the logarithmic mean of $\mu_0$ and $\mu_1$, so it satisfies the sharper bounds $\sqrt{\mu_0 \mu_1} < k < (\mu_0 + \mu_1)/2$.
- The recursion of $W$ is Page's form of repeated sequential probability ratio tests with a lower barrier at zero. [Moustakides' theorem](../../../../../Probability/hypothesis-testing/sequential-tests-and-quickest-change-detection/cusum-time-lorden-delay-le.md) applies to independent counts whose law changes from $P_{\mu_0}$ to $P_{\mu_1}$ at an unknown time, and to the alarm at the first $i \ge 1$ with $W_i \ge c$, for a threshold $c > 0$: among the stopping times of the observed counts whose mean time to false alarm is at least that of this alarm, it has the smallest worst-case mean detection delay in Lorden's sense.
- For $0 < \gamma < 1$ the EWMA statistic weights past counts geometrically, while the CUSUM adds up the differences $y_i - k$ and is set to $0$ whenever the sum would be negative.
- In disease surveillance, $\mu_0$ can be estimated from historical counts, and $\mu_1$ can be taken as the smallest increased mean worth detecting. Both may vary with the season, and then the reference value can depend on time. The threshold $h$ is calibrated against a target mean time to false alarm.

These remarks are not part of the formal statement.

## Proof sketch

The bounds on $k$ follow from $\log t < t - 1$ for $t = \mu_1/\mu_0$ and for $t = \mu_0/\mu_1$. The quotient of the two probabilities in 2 is $e^{-(\mu_1 - \mu_0)} (\mu_1/\mu_0)^m$. Every integer $m \ge 0$ has positive probability under both laws, so the laws are mutually absolutely continuous and the derivative at $m$ is this quotient. Since $a k = \mu_1 - \mu_0$, dividing the logarithm in 2 by $a > 0$ gives $m - k$. So the number that is added to $W_{i-1}$ before the maximum is taken is $a$ times the number $y_i - k$ that is added to $C_{i-1}$. As $a > 0$, $\max(a C_{i-1} + a (y_i - k), 0) = a \max(0, C_{i-1} + y_i - k)$, and $W_i = a C_i$ follows by induction; the alarm times then agree. The formula for $z_n$ follows by induction on $n$.

## Sources

- C. I. Siettos and L. Russo, "Mathematical modeling of infectious disease dynamics", Virulence 4 (2013), 295–306, https://doi.org/10.4161/viru.24041, PMCID PMC3710332, section "Statistical-Based Methods for Epidemic Surveillance", subsection "Statistical process control methods including cumulative sum (CUSUM) charts and exponentially weighted moving average (EWMA)-based methods": the CUSUM recursion and alarm, the likelihood-ratio reference value and its Poisson form, and the EWMA recursion and alarm. The source does not prove `μ₀ < k < μ₁`, the identity with Page's CUSUM, the log-likelihood-ratio formula, mutual absolute continuity or the EWMA closed form.
- E. S. Page, "Continuous inspection schemes", Biometrika 41 (1954) 100–115, <https://doi.org/10.2307/2333009>.
