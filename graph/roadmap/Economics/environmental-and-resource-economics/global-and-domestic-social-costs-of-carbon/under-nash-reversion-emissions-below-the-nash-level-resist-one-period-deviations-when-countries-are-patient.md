# One-period deviations under Nash reversion in the repeated emissions game

In the setting of [global and domestic social costs of carbon](global-and-domestic-social-costs-of-carbon-in-efficient-and-nash-emissions.md), with $n$ countries and any real numbers $\alpha_i$, let $\hat x$ be a Nash equilibrium of the emissions game. Write $v_i(y_i, x_{-i})$ for the net benefit of country $i$ when it emits $y_i$ and the others emit $x_{-i}$.

The game is repeated in periods $t = 0, 1, \dots$. After each period every country observes the emissions of all countries, and all countries have the same discount factor $\delta$. The payoffs compared below are evaluated from the current history. For $0 \le \delta < 1$, each is the normalized discounted sum $(1 - \delta)\sum_{t \ge 0} \delta^t v_i(x^t)$ along the continuation obtained by following the strategies after the current action. These continuations are eventually constant. For a profile $x$ with $x_i \in U_i$ for every $i$, the *Nash reversion* strategies play $x$ at every history whose past profiles are all $x$, and $\hat x$ at every other history. A *one-period deviation* of country $i$ at a history changes its emissions in that period only; afterwards every country follows the strategies at the history that results.

**Theorem.**

1. *(Best stage response.)* For every $x$, the net benefit $v_i(y_i, x_{-i})$ is largest over $y_i \in U_i$ at $y_i = \hat x_i$.
2. *(One-period deviations.)* Let $0 < \delta < 1$. Under the Nash reversion strategies for $x$, country $i$ gains from no one-period deviation, at any history, if and only if

    $$
    \frac{1 - \delta}{\delta}\big(v_i(\hat x_i, x_{-i}) - v_i(x)\big) \le v_i(x) - v_i(\hat x).
    $$

3. *(Patience.)* If $v_i(x) > v_i(\hat x)$ for every $i$, there is $\bar\delta < 1$ such that for $\bar\delta \le \delta < 1$ no country gains from a one-period deviation, at any history, under the Nash reversion strategies for $x$. In particular this holds for an efficient profile $x^\ast$ with $v_i(x^\ast) > v_i(\hat x)$ for every $i$. With $\mathbf 1 = (1, \dots, 1)$, the derivative of $v_i(\hat x + \varepsilon\mathbf 1)$ in $\varepsilon$ at $\varepsilon = 0$ is $\alpha_i(1 - n)$ for every $i$. If $n \ge 2$ and $\alpha_i > 0$ for every $i$, there is $\varepsilon_0 < 0$ such that for $\varepsilon_0 < \varepsilon < 0$ every $\hat x_i + \varepsilon$ lies in $U_i$ and $v_i(\hat x + \varepsilon\mathbf 1) > v_i(\hat x)$ for every $i$.
4. *(Nash play.)* Let $0 \le \delta < 1$. If $\hat x$ is played at every history, no country gains from a one-period deviation, at any history.

## Remarks

In part 1, $\hat x_i$ is the only best response of country $i$ in the stage game, whatever $x_{-i}$ is, because $B_i'$ is strictly decreasing.

The theorem is the source's Section 4.2, equations (10)–(12), for one-period deviations. The source's claim beyond the statement: for $n \ge 2$ countries with $\alpha_i > 0$ and $0 < \delta < 1$, the Nash reversion strategies for $x$ form a subgame perfect equilibrium if and only if its (11), the inequality of part 2, holds for every country $i$. This uses the one-shot deviation principle for discounted repeated games. That principle is not restated here, so this page is phrased in terms of one-period deviations.

The source also remarks that transfers support an efficient profile $x^\ast$ when $v_i(x^\ast) - v_i(\hat x) + \tau_i > 0$ for every $i$. This follows from the argument of part 3 applied to the payoffs with transfers: let country $i$ receive $\tau_i$ in every period before which only $x^\ast$ has been played, and nothing in any other period. Then for $\delta$ close enough to $1$ no country gains from a one-period deviation, at any history, under the Nash reversion strategies for $x^\ast$. By part 3 of the page on [moving from Nash to efficient emissions](moving-from-nash-to-efficient-emissions-can-make-a-country-worse-off-without-transfers.md), such transfers with $\sum_i \tau_i = 0$ exist if $n \ge 2$ and $\alpha_i > 0$ for every $i$.

These remarks are not part of the formal statement.

## Proof

*Part 1.* By part 2 of the theorem on [efficient and Nash emissions](global-and-domestic-social-costs-of-carbon-in-efficient-and-nash-emissions.md), the best responses of country $i$ do not depend on the emissions of the others, and $\hat x_i$ is one of them.

*Part 2.* At a history with a past profile other than $x$, everyone plays $\hat x$ from then on, whatever country $i$ does now, so by part 1 it gains nothing. At any other history, conformity yields $v_i(x)$. Emitting $y_i \ne x_i$ once yields $(1 - \delta)v_i(y_i, x_{-i}) + \delta v_i(\hat x)$, which by part 1 is at most

$$
(1 - \delta)v_i(\hat x_i, x_{-i}) + \delta v_i(\hat x).
$$

If $x_i \ne \hat x_i$, this bound is attained at $y_i = \hat x_i$. If $x_i = \hat x_i$, it is the supremum over $y_i \ne x_i$, because $U_i$ is open and $v_i(\cdot, x_{-i})$ is continuous. In both cases no deviation is profitable if and only if $v_i(x)$ is at least this bound. Rearranging and dividing by $\delta$ gives the inequality.

*Part 3.* The left side of the inequality is nonnegative by part 1 and tends to $0$ as $\delta \to 1$, while the right side is a fixed positive number for each of the finitely many countries. With $\hat X = \sum_j \hat x_j$, the derivative of

$$
v_i(\hat x + \varepsilon\mathbf 1) = B_i(\hat x_i + \varepsilon) - \alpha_i(\hat X + n\varepsilon)
$$

at $\varepsilon = 0$ is $B_i'(\hat x_i) - n\alpha_i = \alpha_i(1 - n)$. If $n \ge 2$ and $\alpha_i > 0$, it is negative, so $v_i(\hat x + \varepsilon\mathbf 1) > v_i(\hat x)$ for small $\varepsilon < 0$.

*Part 4.* Later play does not depend on the deviation, and by part 1 the deviation does not raise the net benefit of its own period.

## Sources

- M. J. Kotchen, "Which social cost of carbon? A theoretical perspective", *Journal of the Association of Environmental and Resource Economists* 5(3):673–694, 2018, <https://doi.org/10.1086/697241>; version of record (author-hosted copy of the published article): Section 4.2, equations (10)–(12), printed pp. 683–685.
