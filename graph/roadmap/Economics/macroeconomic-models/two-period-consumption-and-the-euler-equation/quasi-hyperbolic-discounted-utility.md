# Quasi-hyperbolic discounted utility

Fix a final period $T \in \mathbb{N}$, a *short-term discount factor* $\beta$ and a *long-term discount factor* $\delta$ with $0 < \beta \le 1$ and $0 < \delta \le 1$. A utility stream is a sequence $u = (u_0, u_1, \dots, u_T)$ of real numbers, where $u_s$ is the instantaneous utility in period $s$. For a period $t$ with $0 \le t \le T$, the quasi-hyperbolic discounted utility of $u$ evaluated at period $t$ is

$$U_t^{\beta, \delta}(u) = u_t + \beta \sum_{\tau = 1}^{T - t} \delta^{\tau} u_{t + \tau} = u_t + \beta\delta\, u_{t+1} + \beta\delta^2 u_{t+2} + \dots + \beta\delta^{T-t} u_T .$$

In particular, periods before $t$ do not enter $U_t^{\beta, \delta}(u)$, and at the final period the sum is empty, so $U_T^{\beta, \delta}(u) = u_T$.

The same formula defines $U_t^{\beta, \delta}(u)$ for all real $\beta$ and $\delta$; the ranges above are the intended ones.

See [exponential discounted utility](exponential-discounted-utility.md) for the case $\beta = 1$, and [quasi-hyperbolic weak preference at a period](quasi-hyperbolic-weak-preference-at-a-period.md) for the ranking of utility streams by $U_t^{\beta, \delta}$.

## Remarks

The source's claims beyond the statement above. The usual assumptions are $\beta < 1$ and $\delta$ close to $1$; for example, with $\beta = 2/3$ and $\delta = 1$ every future period receives the weight $2/3$ relative to the current period, so all discounting falls between the present and the future (slide 41). The source writes the sums without a final period; the finite final period $T$, which keeps every sum finite, is this page's convention.

## Sources

- F. Schilbach, *14.13 Psychology and Economics*, MIT OpenCourseWare, spring 2020, Lectures 3 and 4, "Time Preferences (Theory)" (slides dated 10 and 12 February 2020): slide 40 (quasi-hyperbolic discounting at period $t$, with $0 < \beta \le 1$ and $0 < \delta \le 1$) and slide 41 (the usual parameter assumptions and the example $\beta = 2/3$, $\delta = 1$). <https://ocw.mit.edu/courses/14-13-psychology-and-economics-spring-2020/resources/mit14_13s20_lec3_4/>
- D. Laibson, "Golden eggs and hyperbolic discounting", *Quarterly Journal of Economics* 112(2) (1997), 443–478, <https://doi.org/10.1162/003355397555253> (not read; unverified); slides 40 and 41 attribute the quasi-hyperbolic form to this paper.

## Related topics

- [Exponential discounted utility](exponential-discounted-utility.md)
- [Quasi-hyperbolic weak preference at a period](quasi-hyperbolic-weak-preference-at-a-period.md)
- [Quasi-hyperbolic discounting axioms](../../choice-and-utility/risk-and-time-preferences/quasi-hyperbolic-discounting-axioms/README.md): a related infinite-horizon representation, $u(x_0) + \sum_{t \ge 1} \delta^t v(x_t)$ with $0 < \delta < 1$, which has separate utility functions $u$ and $v$ for present and future consumption.
