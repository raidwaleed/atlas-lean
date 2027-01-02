# Exponential discounted utility

Fix a final period $T \in \mathbb{N}$ and a *discount factor* $\delta$ with $0 < \delta \le 1$. For a utility stream $u = (u_0, u_1, \dots, u_T)$ of real numbers, where $u_s$ is the instantaneous utility in period $s$, and a period $t$ with $0 \le t \le T$, the exponential discounted utility of $u$ evaluated at period $t$ is

$$U_t^{\delta}(u) = \sum_{\tau = 0}^{T - t} \delta^{\tau} u_{t + \tau} = u_t + \delta u_{t+1} + \dots + \delta^{T - t} u_T .$$

In particular, periods before $t$ do not enter $U_t^{\delta}(u)$, and $U_T^{\delta}(u) = u_T$.

The same formula, with $0^0 = 1$, defines $U_t^{\delta}(u)$ for every real $\delta$; the range above is the intended one.

See [quasi-hyperbolic discounted utility](quasi-hyperbolic-discounted-utility.md) for the form with an additional weight $\beta$ on all later periods.

## Remarks

Exponential discounted utility is the case $\beta = 1$ of quasi-hyperbolic discounted utility: $U_t^{\delta}(u) = U_t^{1, \delta}(u)$.

The finite final period $T$, which keeps every sum finite, is this page's convention; the source writes the sums without a final period.

## Sources

- F. Schilbach, *14.13 Psychology and Economics*, MIT OpenCourseWare, spring 2020, Lectures 3 and 4, "Time Preferences (Theory)" (slides dated 10 and 12 February 2020): slide 11 (exponential discounted utility) and slide 40 (exponential discounting at period $t$). <https://ocw.mit.edu/courses/14-13-psychology-and-economics-spring-2020/resources/mit14_13s20_lec3_4/>
- P. A. Samuelson, "A note on measurement of utility", *Review of Economic Studies* 4(2) (1937), 155–161, <https://doi.org/10.2307/2967612> (not read; unverified); slide 11 attributes exponential discounted utility to this paper.

## Related topics

- [Dynamic consistency of exponential discounting](exponential-discounting-is-dynamically-consistent.md)
- [Lifetime utility along the budget line](lifetime-utility.md): the two-period case, where $\beta$ denotes the ordinary discount factor.
