# Competitive and submissive memory-one strategies

**Setting.** In each round of the iterated prisoner's dilemma, the two players independently
choose whether to cooperate ($C$) or defect ($D$) given the history of earlier outcomes. Each
player's probability of cooperating may depend on that entire history. A memory-one strategy
$p = (p_{CC}, p_{CD}, p_{DC}, p_{DD}; p_0) \in [0,1]^5$ cooperates with probability $p_0$ in
the first round and $p_o$ after outcome $o$, with the player's own action first.

Use the outcome order $CC, CD, DC, DD$ from player I's perspective, as in
[memory-one partner strategies in the iterated prisoner's dilemma](memory-one-partner-strategies-in-the-iterated-prisoners-dilemma.md).
Here the real stage payoffs satisfy $T > R > P > S$, with no further condition on $2R$ relative
to $T + S$, and the discount factor satisfies $0 < \delta < 1$. For any pair of strategies, let
$v(t)$ be the outcome distribution in round $t$, starting at $t = 0$, and let
$v = (1 - \delta) \sum_{t \ge 0} \delta^t v(t)$. The mean payoffs
$\pi_I = v \cdot (R,S,T,P)$ and $\pi_{II} = v \cdot (R,T,S,P)$ satisfy
$\pi_I - \pi_{II} = (T - S)(v_{DC} - v_{CD})$.

**Definitions.** A strategy for player I is **competitive** if $\pi_I \ge \pi_{II}$ against every
co-player, and **submissive** if $\pi_I \le \pi_{II}$ against every co-player.

**Proposition (competitive).** For a memory-one strategy $p$ the following are equivalent:

1. $p$ is competitive;
2. $\pi_I \ge \pi_{II}$ against AllD $= (0, 0, 0, 0; 0)$ and against $(0, 0, 0, 1; 0)$;
3. $p_0 = p_{DD} = 0$ and $\delta (p_{CD} + p_{DC}) \le 1$.

**Proposition (submissive).** For a memory-one strategy $p$ the following are equivalent:

1. $p$ is submissive;
2. $\pi_I \le \pi_{II}$ against AllC $= (1, 1, 1, 1; 1)$ and against $(0, 1, 1, 1; 1)$;
3. $p_0 = p_{CC} = 1$ and $\delta (1 - p_{CD}) + \delta (1 - p_{DC}) \le 1$.

In particular, among memory-one strategies, every competitive strategy is cautious (never first
to cooperate) and every submissive strategy is nice (never first to defect). AllD and Tit-for-Tat
with $p_0 = 0$, namely $(1, 0, 1, 0; 0)$, are competitive.

## Proof sketch

For the competitive case we follow Hilbe, Traulsen and Sigmund (2015, §3, proof of
Proposition 2, equations (26)–(29)). Against AllD,

$$\pi_I - \pi_{II} = -(T - S)\frac{(1 - \delta) p_0 + \delta p_{DD}}{1 + \delta (p_{DD} - p_{CD})}.$$

A nonnegative difference forces $p_0 = p_{DD} = 0$. Under these conditions the difference
against $(0, 0, 0, 1; 0)$ has the sign of $1 - \delta(p_{CD} + p_{DC})$.
Conversely, with $p_0 = p_{DD} = 0$ the memory-one identity (§2, Lemma 1(i)) reads
$\delta p_{DC} v_{DC} = (1 - \delta p_{CC}) v_{CC} + (1 - \delta p_{CD}) v_{CD}$, and
$\delta p_{DC} \le 1 - \delta p_{CD}$ gives $(1 - \delta p_{CD})(v_{DC} - v_{CD}) \ge (1 - \delta p_{CC}) v_{CC} \ge 0$,
so $v_{DC} \ge v_{CD}$.

The authors state the submissive characterization in Proposition 3 without a separate proof.
Here we obtain it by interchanging $C$ and $D$ in the competitive argument.

## Remarks

The source's claims beyond the statement above.

Hilbe, Traulsen and Sigmund (2015, §3, remark after Definition 3(ii)) observe that for
$0 < \delta < 1$, every competitive strategy is cautious: it never cooperates first,
even if it can use the entire history.

**Self-play (derived here).** When both players use the same competitive memory-one strategy,
neither ever cooperates. They start with $DD$ since $p_0 = 0$, and after each $DD$ they
both defect again since $p_{DD} = 0$.

## Sources

- C. Hilbe, A. Traulsen, K. Sigmund, "Partners or rivals? Strategies for the iterated prisoner's
  dilemma", Games and Economic Behavior 92 (2015), Definition 3 and Propositions 2-3,
  <https://doi.org/10.1016/j.geb.2015.05.005> (PMC4547490).
