# Memory-one partner strategies in the iterated prisoner's dilemma

**Setting.** In each round of a repeated game two players choose $C$ or $D$; payoffs to player I are
$R$ (mutual cooperation), $S$ (sucker), $T$ (temptation), $P$ (mutual defection), with
$T > R > P > S$ and $2R > T + S$. Each player's probability of cooperating may depend on the
entire history. Given that history, the players choose independently. With continuation probability
$0 \leq \delta < 1$, the expected payoffs are $\pi_I = g_I \cdot v$, $\pi_{II} = g_{II} \cdot v$, where
$g_I = (R, S, T, P)$, $g_{II} = (R, T, S, P)$ and $v(t)$ is the distribution of the outcomes
$(CC, CD, DC, DD)$ in round $t$. The discounted mean $v = (1 - \delta) \sum_{t \ge 0} \delta^t v(t)$
has nonnegative entries summing to one.

A **memory-one strategy**
$p = (p_{CC}, p_{CD}, p_{DC}, p_{DD}; p_0)$ cooperates first with probability $p_0$ and afterwards with a
probability indexed by the previous outcome, with the player's own action written first. A strategy
is **nice** if it is never the first to defect ($p_0 = p_{CC} = 1$ for memory-one).

**Lemma (memory-one identity).** If player I uses $p$ and player II uses any strategy, then with
$\tilde{p} = (p_{CC}, p_{CD}, p_{DC}, p_{DD})$ and $g_0 = (1, 1, 0, 0)$,

$$(\delta \tilde{p} - g_0) \cdot v = -(1 - \delta) p_0.$$

Without discounting, if the means $\frac{1}{n+1}\sum_{t=0}^n v(t)$ converge to $v'$, then
$(\tilde{p} - g_0) \cdot v' = 0$.

**Definition.** A **partner strategy** is a nice strategy such that, whatever the co-player does,
$\pi_I < R \Rightarrow \pi_{II} < R$. A partner strategy is a Nash equilibrium against itself, and every
best reply to it yields both players exactly $R$.

**Proposition.** For a nice memory-one strategy $p$ the following are equivalent:

1. $p$ is a partner strategy;
2. against AllD $= (0, 0, 0, 0; 0)$ and against $(0, 1, 1, 1; 0)$ the co-player earns less than $R$;
3. $B_1 < 0$ and $B_2 < 0$, with $B_1$ and $B_2$ defined below.

Here

$$B_1 = \delta (T - R) p_{DD} - \delta (R - P)(1 - p_{CD}) + (1 - \delta)(T - R),$$

$$B_2 = \delta (T - R) p_{DC} - \delta (R - S)(1 - p_{CD}) + (1 - \delta)(T - R).$$

**Corollary.** A memory-one partner strategy exists if and only if Grim $= (1, 0, 0, 0; 1)$ is one, that
is, if and only if $\delta > \frac{T - R}{T - P}$. Tit-for-Tat $= (1, 0, 1, 0; 1)$ is a partner strategy
if and only if $\delta > \frac{T - R}{T - P}$ and $\delta > \frac{T - R}{R - S}$; win-stay lose-shift
$= (1, 0, 0, 1; 1)$ if and only if $\delta > \frac{T - R}{R - P}$ and $\delta > \frac{T - R}{T - S}$.

## Proof sketch

The lemma telescopes the probability $q_I(t)$ that player I cooperates in round $t$: $\delta q_I(t+1) - q_I(t) =
(\delta \tilde{p} - g_0) \cdot v(t)$, and the normalized discounted sum of the left side is $-(1 - \delta) p_0$. If $\delta(1-p_{CD})=0$ and $p$ is nice, AllD earns $T$ and both $B_i$ are nonnegative. Otherwise, for a
nice $p$, this identity and $\mathbf{1} \cdot v = 1$ express $v_{CD}$ through $v_{DC}$ and $v_{DD}$, and
then $\pi_{II} \ge R$ becomes $B_2 v_{DC} + B_1 v_{DD} \ge 0$. Negative $B_1, B_2$ force
$v_{DC} = v_{DD} = v_{CD} = 0$, so $\pi_I = \pi_{II} = R$. The two test strategies realize the extreme
directions $v_{DD}>0,v_{DC}=0$ and $v_{DC}>0,v_{DD}=0$, respectively. Both start with $CD$, so the total payoff is strictly below $2R$ and a partner must give each test opponent less than $R$. Both $B_i$ are minimized by
$p_{CD} = p_{DC} = p_{DD} = 0$, so Grim is a partner whenever any
memory-one strategy is. The same identity underlies the Press-Dyson
zero-determinant strategies.

## Sources

- C. Hilbe, A. Traulsen, K. Sigmund, "Partners or rivals? Strategies for the iterated prisoner's
  dilemma", Games and Economic Behavior 92 (2015), Lemmas 1-2, Definition 3, Proposition 1 and
  Corollary 1, <https://doi.org/10.1016/j.geb.2015.05.005> (PMC4547490).
