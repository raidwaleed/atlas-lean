# Block sums of centred trace products tend to zero almost surely

In the setting of the [mean and fluctuation bound for a Markov eligibility trace](forgetting-the-past-in-a-finite-markov-trace-observation.md), with its chain $(i_t)$, its observations $Y_t=z_tu(i_t,i_{t+1})^\top$ and its limiting mean $M$, let $(\alpha_t)_{t\ge0}$ be deterministic real numbers with $\sum_t\alpha_t^2<\infty$, and let $0=t_0<t_1<t_2<\cdots$ be deterministic integers. Put

$$
G_k=\sum_{t_k\le t<t_{k+1}}\alpha_t\,(Y_t-M)\qquad(k\ge0).
$$

Then $\sum_k\lVert G_k\rVert_F^2<\infty$ almost surely, so $G_k\to0$ almost surely as $k\to\infty$.

## Depends on

- [Forgetting the past in a finite Markov trace observation](forgetting-the-past-in-a-finite-markov-trace-observation.md)

## Proof depends on

- [A square-sum estimate for weighted trace fluctuations](a-square-sum-estimate-for-weighted-trace-fluctuations.md), for the weighted second-moment bound
- [Monotone convergence theorem with suprema](../../../../../../MeasureTheory/integration/monotone-convergence-theorem/lintegral-i-sup.md), for the integral of the series of the $\lVert G_k\rVert_F^2$
- [A nonnegative function with finite integral is finite almost everywhere](../../../../../../Probability/concentration-inequalities/markov-s-inequality/ae-lt-top.md)

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- Derived here for the trace convention of the [finite Markov trace observation](forgetting-the-past-in-a-finite-markov-trace-observation.md).
