# Dynamic consistency of exponential discounting

Fix a final period $T \ge 1$ and a discount factor $0 < \delta \le 1$, and let $U_t$ be [exponential discounted utility](exponential-discounted-utility.md) evaluated at period $t$, so that $U_t(u) = \sum_{\tau = 0}^{T - t} \delta^{\tau} u_{t + \tau}$ for a utility stream $u = (u_0, \dots, u_T)$. Let $A$ and $B$ be two actions taken in period $1$, with utility streams $u(A) = (u_0, u_1(A), \dots, u_T(A))$ and $u(B) = (u_0, u_1(B), \dots, u_T(B))$ that agree in period $0$. Then

$$U_0(u(A)) \ge U_0(u(B)) \implies U_1(u(A)) \ge U_1(u(B)) .$$

That is, if the period-$0$ self weakly prefers action $A$ to action $B$, then so does the period-$1$ self, who takes the action: the ranking planned in advance carries over to the time of the choice.

## Remarks

The source's claims beyond the statement above. Dynamic (time) consistency means that a choice planned for a future date is still the preferred choice when that date arrives (here the options of such a choice are taken to agree in all periods before that date). Exponential discounting has this property because, at every date of evaluation, the weight of each later period is $\delta$ times the weight of the period before it (slide 28). With $\beta = 1/2$, $\delta = 1$ and $T \ge 2$, [quasi-hyperbolic discounted utility](quasi-hyperbolic-discounted-utility.md) does not have this property, as [Present bias reverses a planned choice](present-bias-reverses-a-planned-choice.md) states (slide 44).

## Depends on

- [Exponential discounted utility](exponential-discounted-utility.md)

## Proof depends on

None.

## Sources

- F. Schilbach, *14.13 Psychology and Economics*, MIT OpenCourseWare, spring 2020, Lectures 3 and 4, "Time Preferences (Theory)" (slides dated 10 and 12 February 2020): slide 28 (dynamic consistency) and slide 29 (the comparison of two period-$1$ actions $A$ and $B$ by the period-$0$ and period-$1$ selves, and the conclusion that exponential discounting implies dynamic consistency). <https://ocw.mit.edu/courses/14-13-psychology-and-economics-spring-2020/resources/mit14_13s20_lec3_4/>
