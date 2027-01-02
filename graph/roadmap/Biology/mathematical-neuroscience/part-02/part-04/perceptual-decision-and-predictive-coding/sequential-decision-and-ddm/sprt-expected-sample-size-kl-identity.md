# Expected sample size of the SPRT via Wald's equation and Kullback–Leibler divergence

**Theorem.** Let $P_0, P_1$ be distinct mutually absolutely continuous probability measures on a measurable space, and let the observations $X_1,X_2,\ldots$ be independent with common law $P_0$ or $P_1$. Write $\mathbb{P}_j$ and $\mathbb{E}_j$ for probability and expectation when the common law is $P_j$. Suppose that the log-likelihood increment $Z_i = \ln(dP_1/dP_0)(X_i)$ is integrable under both laws. Let $\Lambda_n=Z_1+\cdots+Z_n$, and let $N$ be the stopping time of [Wald's sequential probability ratio test](../../../../../../Probability/hypothesis-testing/sequential-tests-and-quickest-change-detection/sprt-time.md) with boundaries $a < 0 < b$: the first $n\ge1$ with $\Lambda_n\le a$ or $\Lambda_n\ge b$, and $\infty$ if there is none. Suppose that $\mathbb{E}_1[N] < \infty$ and $\mathbb{E}_0[N] < \infty$. Then both Kullback–Leibler divergences are finite and positive:

$$
D_{\mathrm{KL}}(P_1 \,\|\, P_0) = \mathbb{E}_1[Z_1] \in (0, \infty), \qquad D_{\mathrm{KL}}(P_0 \,\|\, P_1) = -\mathbb{E}_0[Z_1] \in (0, \infty),
$$

and

$$
\mathbb{E}_1[N] = \frac{\mathbb{E}_1[\Lambda_N]}{D_{\mathrm{KL}}(P_1 \,\|\, P_0)}, \qquad \mathbb{E}_0[N] = \frac{-\mathbb{E}_0[\Lambda_N]}{D_{\mathrm{KL}}(P_0 \,\|\, P_1)}.
$$

Suppose in addition that there is no overshoot: $\Lambda_N \in \{a, b\}$ almost surely under both laws. With the error probabilities $\alpha=\mathbb{P}_0(N<\infty,\ \Lambda_N\ge b)$ and $\beta=\mathbb{P}_1(N<\infty,\ \Lambda_N\le a)$, these formulas become

$$
\mathbb{E}_1[N] = \frac{(1 - \beta)b + \beta a}{D_{\mathrm{KL}}(P_1 \,\|\, P_0)}, \qquad \mathbb{E}_0[N] = \frac{-(1 - \alpha)a - \alpha b}{D_{\mathrm{KL}}(P_0 \,\|\, P_1)}.
$$

## Remarks

The source's claims beyond the statement above. When the stopped statistic may pass a boundary, the last two right-hand sides serve as the zero-overshoot approximations of the expected sample sizes. No bound for their error is given here.

The two divergences are finite and positive without any assumption on $N$, because $P_0\ne P_1$ and the increments are integrable. The assumption on the two expected sample sizes always holds. Since $P_0$ and $P_1$ are distinct and mutually absolutely continuous, $Z_1$ is not almost surely $0$ under either law. So, under each law, there is a $c>0$ such that $Z_1\ge c$ has positive probability or $Z_1\le-c$ has. An integer $r\ge(b-a)/c$ of such increments in a row end the test, so each block of $r$ observations ends it with at least a fixed positive probability, and $N$ has finite mean. This argument is derived here.

## Proof sketch

Under either law the increments $Z_i$ are i.i.d. and integrable, and $Z_k$ is independent of the first $k-1$ observations. The stopping time $N$ has finite mean, so it is finite almost surely. [Wald's equation](../../../../../../Probability/martingales/wald-s-equations/wald-s-equation/wald-equation.md), applied to $N\wedge m$ with $m\to\infty$, gives $\mathbb{E}_j[\Lambda_N] = \mathbb{E}_j[Z_1]\,\mathbb{E}_j[N]$; the difference of the left sides for $N$ and $N\wedge m$ is at most $\mathbb{E}_j|Z_1|\,\mathbb{E}_j[(N-m)_+]\to0$ in absolute value. Since $P_0 \ne P_1$, both Kullback–Leibler divergences are strictly positive, allowing exact division. Without overshoot, $\Lambda_N$ takes the value $b$ with probability $1-\beta$ and $a$ with probability $\beta$ under the law $P_1$, and the value $a$ with probability $1-\alpha$ and $b$ with probability $\alpha$ under the law $P_0$; this gives the two expectations of $\Lambda_N$.

## Sources

- A. Wald, "Sequential tests of statistical hypotheses," *Annals of Mathematical Statistics* 16(2) (1945), 117–186, §3. <https://doi.org/10.1214/aoms/1177731118>
- D. Siegmund, *Sequential Analysis: Tests and Confidence Intervals*, Springer, 1985, Ch. II, §2. <https://doi.org/10.1007/978-1-4757-1862-1>
- R. Bogacz, E. Brown, J. Moehlis, P. Holmes, and J. D. Cohen, "The physics of optimal decision making: a formal analysis of models of performance in two-alternative forced-choice tasks," *Psychological Review* 113(4) (2006), 700–765, Appendix A, Eqs. (A10)–(A11) (the zero-overshoot approximations). <https://doi.org/10.1037/0033-295X.113.4.700>
